#!/usr/bin/env python3
"""Pure-NumPy/SciPy imaginary-time Suzuki-Trotter MPS/MPO purification simulator.

Represents A_beta = exp(-beta * H / 2) as an MPS with local physical dimension 4
(computational vectorization basis {|0><0|, |0><1|, |1><0|, |1><1|}, index = 2*ket + bra).
Uses sweep-based canonical TEBD with 2nd-order Strang or 4th-order Suzuki-Trotter
decompositions and tracks log-norms explicitly to prevent overflow up to n = 64+ qubits.
"""

from __future__ import annotations

import time
from typing import Dict, List, Sequence, Tuple

import numpy as np
from scipy import linalg as la

I2 = np.eye(2, dtype=np.complex128)
X2 = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=np.complex128)
Y2 = np.array([[0.0, -1.0j], [1.0j, 0.0]], dtype=np.complex128)
Z2 = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.complex128)
PAULI_MAT = {"I": I2, "X": X2, "Y": Y2, "Z": Z2}


def _terms_to_local_mat(
    terms: Sequence[Tuple[float, Dict[int, str]]], sites: Sequence[int], real_only: bool
) -> np.ndarray:
    """Build exact 2^|sites| x 2^|sites| Hermitian matrix for a small local block."""
    k = len(sites)
    dim = 1 << k
    dtype = np.float64 if real_only else np.complex128
    mat = np.zeros((dim, dim), dtype=dtype)
    for coeff, pdict in terms:
        if abs(coeff) < 1e-15:
            continue
        op = np.array([[1.0 + 0.0j]], dtype=np.complex128)
        for s in sites:
            op = np.kron(op, PAULI_MAT[pdict.get(s, "I")])
        if real_only:
            mat += coeff * np.real(op)
        else:
            mat += coeff * op
    return 0.5 * (mat + mat.conj().T)


def _is_real_terms(terms: Sequence[Tuple[float, Dict[int, str]]]) -> bool:
    for _, pd in terms:
        if sum(1 for v in pd.values() if v == "Y") % 2 == 1:
            return False
    return True


def _apply_2site_gate(
    A: np.ndarray,
    B: np.ndarray,
    gate: np.ndarray,
    chi_max: int,
    svd_cutoff: float,
    direction: str,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, float]:
    """Apply a 4x4 left-multiplication gate on ket indices of adjacent MPS tensors A, B.

    Returns (A_new, B_new, singular_values_normed, delta_log_norm).
    If direction == 'right', center moves to B_new (A_new is left-isometric).
    If direction == 'left', center moves to A_new (B_new is right-isometric).
    """
    chi_L = A.shape[0]
    chi_R = B.shape[2]
    # theta: (chi_L, 4, 4, chi_R)
    theta = np.tensordot(A, B, axes=(2, 0))
    # Reshape to (chi_L, k1, b1, k2, b2, chi_R) -> (k1, k2, chi_L, b1, b2, chi_R)
    th6 = theta.reshape(chi_L, 2, 2, 2, 2, chi_R)
    perm_in = th6.transpose(1, 3, 0, 2, 4, 5).reshape(4, chi_L * 4 * chi_R)
    out = gate @ perm_in
    theta_new = out.reshape(2, 2, chi_L, 2, 2, chi_R).transpose(2, 0, 3, 1, 4, 5).reshape(chi_L * 4, 4 * chi_R)

    U, s, Vt = np.linalg.svd(theta_new, full_matrices=False)
    smax = float(s[0]) if s.size > 0 else 0.0
    if smax > 0.0:
        keep = int(np.sum(s > svd_cutoff * smax))
        keep = max(1, min(keep, chi_max, s.size))
    else:
        keep = 1
    U = U[:, :keep]
    s = s[:keep]
    Vt = Vt[:keep, :]
    nrm = float(np.linalg.norm(s))
    dlog = float(np.log(max(nrm, 1e-300)))
    s_n = s / max(nrm, 1e-300)

    if direction == "right":
        A_new = U.reshape(chi_L, 4, keep)
        B_new = (s_n[:, None] * Vt).reshape(keep, 4, chi_R)
    else:
        A_new = (U * s_n[None, :]).reshape(chi_L, 4, keep)
        B_new = Vt.reshape(keep, 4, chi_R)
    return A_new, B_new, s_n, dlog


def _apply_3site_gate(
    A: np.ndarray,
    B: np.ndarray,
    C: np.ndarray,
    gate: np.ndarray,
    chi_max: int,
    svd_cutoff: float,
    direction: str,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, float]:
    """Apply an 8x8 left-multiplication gate on ket indices of three adjacent MPS tensors.

    direction == 'right': output center on C (A, B left-isometric).
    direction == 'left':  output center on A (B, C right-isometric).
    """
    chi_L = A.shape[0]
    chi_R = C.shape[2]
    t1 = np.tensordot(A, B, axes=(2, 0))  # (chi_L, 4, 4, chi_M)
    theta = np.tensordot(t1, C, axes=(3, 0))  # (chi_L, 4, 4, 4, chi_R)
    th8 = theta.reshape(chi_L, 2, 2, 2, 2, 2, 2, chi_R)
    perm_in = th8.transpose(1, 3, 5, 0, 2, 4, 6, 7).reshape(8, chi_L * 8 * chi_R)
    out = gate @ perm_in
    theta_new = out.reshape(2, 2, 2, chi_L, 2, 2, 2, chi_R).transpose(3, 0, 4, 1, 5, 2, 6, 7)
    dlog_tot = 0.0

    if direction == "right":
        m1 = theta_new.reshape(chi_L * 4, 16 * chi_R)
        U1, s1, Vt1 = np.linalg.svd(m1, full_matrices=False)
        k1 = max(1, min(int(np.sum(s1 > svd_cutoff * max(s1[0], 1e-300))), chi_max, s1.size))
        U1, s1, Vt1 = U1[:, :k1], s1[:k1], Vt1[:k1, :]
        n1 = float(np.linalg.norm(s1))
        dlog_tot += float(np.log(max(n1, 1e-300)))
        A_new = U1.reshape(chi_L, 4, k1)
        rem = ((s1 / max(n1, 1e-300))[:, None] * Vt1).reshape(k1 * 4, 4 * chi_R)

        U2, s2, Vt2 = np.linalg.svd(rem, full_matrices=False)
        k2 = max(1, min(int(np.sum(s2 > svd_cutoff * max(s2[0], 1e-300))), chi_max, s2.size))
        U2, s2, Vt2 = U2[:, :k2], s2[:k2], Vt2[:k2, :]
        n2 = float(np.linalg.norm(s2))
        dlog_tot += float(np.log(max(n2, 1e-300)))
        B_new = U2.reshape(k1, 4, k2)
        C_new = ((s2 / max(n2, 1e-300))[:, None] * Vt2).reshape(k2, 4, chi_R)
    else:
        m1 = theta_new.reshape(chi_L * 16, 4 * chi_R)
        U1, s1, Vt1 = np.linalg.svd(m1, full_matrices=False)
        k2 = max(1, min(int(np.sum(s1 > svd_cutoff * max(s1[0], 1e-300))), chi_max, s1.size))
        U1, s1, Vt1 = U1[:, :k2], s1[:k2], Vt1[:k2, :]
        n1 = float(np.linalg.norm(s1))
        dlog_tot += float(np.log(max(n1, 1e-300)))
        C_new = Vt1.reshape(k2, 4, chi_R)
        rem = (U1 * (s1 / max(n1, 1e-300))[None, :]).reshape(chi_L * 4, 4 * k2)

        U2, s2, Vt2 = np.linalg.svd(rem, full_matrices=False)
        k1 = max(1, min(int(np.sum(s2 > svd_cutoff * max(s2[0], 1e-300))), chi_max, s2.size))
        U2, s2, Vt2 = U2[:, :k1], s2[:k1], Vt2[:k1, :]
        n2 = float(np.linalg.norm(s2))
        dlog_tot += float(np.log(max(n2, 1e-300)))
        A_new = (U2 * (s2 / max(n2, 1e-300))[None, :]).reshape(chi_L, 4, k1)
        B_new = Vt2.reshape(k1, 4, k2)

    return A_new, B_new, C_new, dlog_tot


def _qr_left(A: np.ndarray, B: np.ndarray) -> Tuple[np.ndarray, np.ndarray, float]:
    chi_L, d, chi_M = A.shape
    Q, R = np.linalg.qr(A.reshape(chi_L * d, chi_M), mode="reduced")
    nrm = float(np.linalg.norm(R))
    dlog = float(np.log(max(nrm, 1e-300)))
    R /= max(nrm, 1e-300)
    k = Q.shape[1]
    return Q.reshape(chi_L, d, k), np.tensordot(R, B, axes=(1, 0)), dlog


def _qr_right(A: np.ndarray, B: np.ndarray) -> Tuple[np.ndarray, np.ndarray, float]:
    chi_M, d, chi_R = B.shape
    Q, R = np.linalg.qr(B.reshape(chi_M, d * chi_R).T, mode="reduced")
    nrm = float(np.linalg.norm(R))
    dlog = float(np.log(max(nrm, 1e-300)))
    R /= max(nrm, 1e-300)
    k = Q.shape[1]
    return np.tensordot(A, R.T, axes=(2, 0)), Q.T.reshape(k, d, chi_R), dlog


def _move_center(mps: List[np.ndarray], cur: int, target: int) -> Tuple[int, float]:
    dlog = 0.0
    while cur < target:
        mps[cur], mps[cur + 1], dl = _qr_left(mps[cur], mps[cur + 1])
        dlog += dl
        cur += 1
    while cur > target:
        mps[cur - 1], mps[cur], dl = _qr_right(mps[cur - 1], mps[cur])
        dlog += dl
        cur -= 1
    return cur, dlog


def _init_identity_mps(n: int, dtype: np.dtype) -> Tuple[List[np.ndarray], float]:
    """Initialize unnormalized vec(I_2)^{otimes n} in normalized MPS form with exact log_norm."""
    mps = []
    vec = np.array([1.0, 0.0, 0.0, 1.0], dtype=dtype) / np.sqrt(2.0)
    for _ in range(n):
        mps.append(vec.reshape(1, 4, 1).copy())
    return mps, 0.5 * n * float(np.log(2.0))


def _group_terms_to_gates(
    terms: Sequence[Tuple[float, Dict[int, str]]],
    n: int,
    max_span: int,
) -> Tuple[List[np.ndarray], bool]:
    """Partition local Pauli terms (max support span <= max_span) into local matrices h_i on [i..i+span-1]."""
    real_only = _is_real_terms(terms)
    dtype = np.float64 if real_only else np.complex128
    if n < max_span:
        # Handle tiny subsystems cleanly by caller
        pass
    n_blocks = max(1, n - max_span + 1)
    buckets: List[List[Tuple[float, Dict[int, str]]]] = [[] for _ in range(n_blocks)]
    for c, pd in terms:
        if abs(c) < 1e-15:
            continue
        supp = sorted(s for s, p in pd.items() if p != "I")
        if not supp:
            # Scalar identity term goes into block 0
            buckets[0].append((c, pd))
            continue
        lo, hi = supp[0], supp[-1]
        if hi - lo + 1 > max_span:
            raise ValueError(f"Term support {supp} exceeds max_span={max_span}")
        # Choose earliest valid window [start, start + max_span - 1] containing [lo, hi]
        start = max(0, min(lo, n_blocks - 1))
        if hi >= start + max_span:
            start = hi - max_span + 1
        buckets[start].append((c, pd))

    h_mats = [
        _terms_to_local_mat(buckets[i], list(range(i, min(i + max_span, n))), real_only)
        for i in range(n_blocks)
    ]
    return h_mats, real_only


def _evolve_2site_suzuki(
    mps: List[np.ndarray],
    h_mats: List[np.ndarray],
    tau: float,
    n_steps: int,
    chi_max: int,
    svd_cutoff: float,
    order: int = 4,
) -> float:
    """Evolve MPS by exp(-tau * sum_i h_{i,i+1}) using 2nd- or 4th-order Suzuki-Trotter."""
    n = len(mps)
    if n == 1:
        g = la.expm(-tau * h_mats[0])
        v = g @ mps[0].reshape(2, 2)
        nrm = float(np.linalg.norm(v))
        mps[0] = (v / max(nrm, 1e-300)).reshape(1, 4, 1)
        return float(np.log(max(nrm, 1e-300)))

    dt = tau / n_steps
    # Suzuki weights
    if order == 4:
        p = 1.0 / (4.0 - 4.0 ** (1.0 / 3.0))
        sub_dts = [p * dt, p * dt, (1.0 - 4.0 * p) * dt, p * dt, p * dt]
    else:
        sub_dts = [dt]

    # Cache matrix exponentials for unique sub_dt values
    gate_cache: Dict[float, Tuple[List[np.ndarray], List[np.ndarray]]] = {}
    for s_dt in sub_dts:
        key = round(s_dt, 15)
        if key not in gate_cache:
            half_g = [la.expm(-0.5 * s_dt * h) for h in h_mats]
            full_g = [la.expm(-s_dt * h) for h in h_mats]
            gate_cache[key] = (half_g, full_g)

    # Put center at 0 initially
    log_norm = 0.0
    cur, dl = _move_center(mps, n - 1, 0)
    log_norm += dl
    even_bonds = list(range(0, n - 1, 2))
    odd_bonds = list(range(1, n - 1, 2))

    # Build fused sequence of (sub_dt_half, sub_dt_full) for all steps
    all_sub_keys = [round(s_dt, 15) for _ in range(n_steps) for s_dt in sub_dts]
    for idx_k, key in enumerate(all_sub_keys):
        half_g, full_g = gate_cache[key]
        # Half even sweep left -> right
        for b in even_bonds:
            cur, dl = _move_center(mps, cur, b)
            log_norm += dl
            mps[b], mps[b + 1], _, dl = _apply_2site_gate(
                mps[b], mps[b + 1], half_g[b], chi_max, svd_cutoff, "right"
            )
            log_norm += dl
            cur = b + 1
        # Full odd sweep right -> left
        for b in reversed(odd_bonds):
            cur, dl = _move_center(mps, cur, b + 1)
            log_norm += dl
            mps[b], mps[b + 1], _, dl = _apply_2site_gate(
                mps[b], mps[b + 1], full_g[b], chi_max, svd_cutoff, "left"
            )
            log_norm += dl
            cur = b
        # Half even sweep left -> right
        for b in even_bonds:
            cur, dl = _move_center(mps, cur, b)
            log_norm += dl
            mps[b], mps[b + 1], _, dl = _apply_2site_gate(
                mps[b], mps[b + 1], half_g[b], chi_max, svd_cutoff, "right"
            )
            log_norm += dl
            cur = b + 1
    return log_norm


def _evolve_3site_suzuki(
    mps: List[np.ndarray],
    h_mats: List[np.ndarray],
    tau: float,
    n_steps: int,
    chi_max: int,
    svd_cutoff: float,
    order: int = 2,
) -> float:
    """Evolve MPS by exp(-tau * sum_i h_{i,i+1,i+2}) using 3-color Strang or Suzuki-4 splitting."""
    n = len(mps)
    if n <= 2:
        # Direct exact expm on 1 or 2 sites
        return _evolve_2site_suzuki(mps, h_mats, tau, n_steps, chi_max, svd_cutoff, order=4)

    dt = tau / n_steps
    if order == 4:
        p = 1.0 / (4.0 - 4.0 ** (1.0 / 3.0))
        sub_dts = [p * dt, p * dt, (1.0 - 4.0 * p) * dt, p * dt, p * dt]
    else:
        sub_dts = [dt]

    gate_cache: Dict[float, Tuple[List[np.ndarray], List[np.ndarray]]] = {}
    for s_dt in sub_dts:
        key = round(s_dt, 15)
        if key not in gate_cache:
            half_g = [la.expm(-0.5 * s_dt * h) for h in h_mats]
            full_g = [la.expm(-s_dt * h) for h in h_mats]
            gate_cache[key] = (half_g, full_g)

    layer0 = list(range(0, n - 2, 3))
    layer1 = list(range(1, n - 2, 3))
    layer2 = list(range(2, n - 2, 3))

    log_norm = 0.0
    cur, dl = _move_center(mps, n - 1, 0)
    log_norm += dl

    for _ in range(n_steps):
        for s_dt in sub_dts:
            half_g, full_g = gate_cache[round(s_dt, 15)]
            # L0 (half) -> L1 (half) -> L2 (full) -> L1 (half) -> L0 (half)
            for b in layer0:
                cur, dl = _move_center(mps, cur, b)
                log_norm += dl
                mps[b], mps[b + 1], mps[b + 2], dl = _apply_3site_gate(
                    mps[b], mps[b + 1], mps[b + 2], half_g[b], chi_max, svd_cutoff, "right"
                )
                log_norm += dl
                cur = b + 2
            for b in layer1:
                cur, dl = _move_center(mps, cur, b)
                log_norm += dl
                mps[b], mps[b + 1], mps[b + 2], dl = _apply_3site_gate(
                    mps[b], mps[b + 1], mps[b + 2], half_g[b], chi_max, svd_cutoff, "right"
                )
                log_norm += dl
                cur = b + 2
            for b in reversed(layer2):
                cur, dl = _move_center(mps, cur, b + 2)
                log_norm += dl
                mps[b], mps[b + 1], mps[b + 2], dl = _apply_3site_gate(
                    mps[b], mps[b + 1], mps[b + 2], full_g[b], chi_max, svd_cutoff, "left"
                )
                log_norm += dl
                cur = b
            for b in reversed(layer1):
                cur, dl = _move_center(mps, cur, b + 2)
                log_norm += dl
                mps[b], mps[b + 1], mps[b + 2], dl = _apply_3site_gate(
                    mps[b], mps[b + 1], mps[b + 2], half_g[b], chi_max, svd_cutoff, "left"
                )
                log_norm += dl
                cur = b
            for b in layer0:
                cur, dl = _move_center(mps, cur, b)
                log_norm += dl
                mps[b], mps[b + 1], mps[b + 2], dl = _apply_3site_gate(
                    mps[b], mps[b + 1], mps[b + 2], half_g[b], chi_max, svd_cutoff, "right"
                )
                log_norm += dl
                cur = b + 2
    return log_norm


def _cut_entropies(
    mps: List[np.ndarray], cut: int, alphas: Sequence[float]
) -> Tuple[Dict[str, float], int]:
    """Compute exact Rényi entropies S_alpha across bond (cut - 1, cut) via mixed-canonical SVD."""
    n = len(mps)
    # Right-canonicalize sites cut..n-1, left-canonicalize 0..cut-1 -> center on cut-1
    cur = n - 1
    for i in range(n - 1, cut - 1, -1):
        mps[i - 1], mps[i], _ = _qr_right(mps[i - 1], mps[i])
        cur = i - 1
    for i in range(0, cut - 1):
        mps[i], mps[i + 1], _ = _qr_left(mps[i], mps[i + 1])
        cur = i + 1
    # Now SVD mps[cut-1] reshaped as (chi_L * 4, chi_R)
    T = mps[cut - 1]
    svals = np.linalg.svd(T.reshape(T.shape[0] * 4, T.shape[2]), compute_uv=False)
    probs = (svals ** 2)
    probs = probs / np.sum(probs)
    probs_nz = probs[probs > 1e-26]
    p_max = float(np.max(probs_nz))

    out: Dict[str, float] = {}
    for a in alphas:
        if np.isinf(a):
            key = "inf"
            val = -float(np.log(p_max))
        elif abs(a - 1.0) < 1e-12:
            key = "1.0"
            val = -float(np.sum(probs_nz * np.log(probs_nz)))
        else:
            key = "0.5" if abs(a - 0.5) < 1e-12 else ("2.0" if abs(a - 2.0) < 1e-12 else f"{a:g}")
            scaled = (probs_nz / p_max) ** a
            val = (a * float(np.log(p_max)) + float(np.log(np.sum(scaled)))) / (1.0 - a)
        out[key] = max(0.0, float(val))
    return out, int(svals.size)


def _marginal_rho_contiguous(mps: List[np.ndarray], start: int, length: int) -> np.ndarray:
    """Compute exact reduced thermal density matrix rho = Tr_bulk(A A^H) / Z on contiguous sites [start, start+length).

    Requires mps to represent normalized vec(A_beta) / sqrt(Z_beta).
    """
    n = len(mps)
    end = start + length  # exclusive
    # Put orthogonality center inside [start, end): left-canon 0..start-1, right-canon end..n-1
    for i in range(0, start):
        mps[i], mps[i + 1], _ = _qr_left(mps[i], mps[i + 1])
    for i in range(n - 1, start, -1):
        mps[i - 1], mps[i], _ = _qr_right(mps[i - 1], mps[i])
    # Contract from site start to end-1:
    # For each tensor T of shape (chi_L, 2_k, 2_b, chi_R):
    # Contract left env (initially I_{chi_L}) with T and T^* over chi_L and b!
    env = None
    for i in range(start, end):
        T = mps[i].reshape(mps[i].shape[0], 2, 2, mps[i].shape[2])
        if env is None:
            # env[k_i, kp_i, r, rp] = sum_{l, b} T[l, k, b, r] * conj(T[l, kp, b, rp])
            env = np.einsum("lkbr,lpbq->kprq", T, np.conj(T), optimize=True)
        else:
            # prev env: (K, KP, r, rp); T: (r, k, b, r2); conj(T): (rp, kp, b, r2p)
            # -> (K, k, KP, kp, r2, r2p)
            d_prev = env.shape[0]
            env_n = np.einsum("ABlr,lkbs,rpbq->AkBpsq", env, T, np.conj(T), optimize=True)
            env = env_n.reshape(d_prev * 2, d_prev * 2, T.shape[3], T.shape[3])
    # Trace over remaining right bond r == rp (since right sites are right-isometric!)
    rho = np.einsum("kprr->kp", env)
    rho = 0.5 * (rho + rho.conj().T)
    tr = float(np.real(np.trace(rho)))
    return rho / tr


def run_mpo_instance(
    all_terms: Sequence[Tuple[float, Dict[int, str]]],
    HL_terms: Sequence[Tuple[float, Dict[int, str]]],
    HR_terms: Sequence[Tuple[float, Dict[int, str]]],
    V_tr_terms: Sequence[Tuple[float, Dict[int, str]]],
    gamma_tr_0: float,
    V_tr_op_norm: float,
    B_basis_tr: float,
    n: int,
    cut: int,
    beta: float,
    max_span: int = 2,
    dt: float = 0.02,
    chi_max: int = 128,
    svd_cutoff: float = 1e-12,
    order: int = 4,
    alphas: Sequence[float] = (0.25, 0.5, 1.0, 2.0, np.inf),
) -> Dict[str, object]:
    """Run imaginary-time MPO purification for H, H_L, and H_R on sites [0..n-1] split at [0..cut-1] | [cut..n-1]."""
    t0 = time.perf_counter()
    tau = 0.5 * beta
    n_steps = max(1, int(np.ceil(tau / dt)))

    # 1. Full H evolution
    h_full, real_full = _group_terms_to_gates(all_terms, n, max_span)
    dtype_full = np.float64 if real_full else np.complex128
    mps_H, logn0_H = _init_identity_mps(n, dtype_full)
    if max_span <= 2:
        dlog_H = _evolve_2site_suzuki(mps_H, h_full, tau, n_steps, chi_max, svd_cutoff, order=order)
    else:
        dlog_H = _evolve_3site_suzuki(mps_H, h_full, tau, n_steps, chi_max, svd_cutoff, order=order)
    logZ_H = 2.0 * (logn0_H + dlog_H)
    ent, chi_cut = _cut_entropies(mps_H, cut, alphas)
    t_full = time.perf_counter() - t0

    # 2. Decoupled H_L evolution
    t1 = time.perf_counter()
    nL = cut
    h_L, real_L = _group_terms_to_gates(HL_terms, nL, min(max_span, nL))
    dtype_L = np.float64 if real_L else np.complex128
    mps_L, logn0_L = _init_identity_mps(nL, dtype_L)
    if min(max_span, nL) <= 2:
        dlog_L = _evolve_2site_suzuki(mps_L, h_L, tau, n_steps, chi_max, svd_cutoff, order=order)
    else:
        dlog_L = _evolve_3site_suzuki(mps_L, h_L, tau, n_steps, chi_max, svd_cutoff, order=order)
    logZ_L = 2.0 * (logn0_L + dlog_L)

    # 3. Decoupled H_R evolution (re-index sites by subtracting cut)
    nR = n - cut
    HR_shift = [(c, {s - cut: p for s, p in pd.items()}) for c, pd in HR_terms]
    h_R, real_R = _group_terms_to_gates(HR_shift, nR, min(max_span, nR))
    dtype_R = np.float64 if real_R else np.complex128
    mps_R, logn0_R = _init_identity_mps(nR, dtype_R)
    if min(max_span, nR) <= 2:
        dlog_R = _evolve_2site_suzuki(mps_R, h_R, tau, n_steps, chi_max, svd_cutoff, order=order)
    else:
        dlog_R = _evolve_3site_suzuki(mps_R, h_R, tau, n_steps, chi_max, svd_cutoff, order=order)
    logZ_R = 2.0 * (logn0_R + dlog_R)
    t_LR = time.perf_counter() - t1

    # 4. Compute boundary expectation Tr(rho_0 V_tr) for scalable Z-free bound
    bL = sorted({s for _, pd in V_tr_terms for s in range(cut) if pd.get(s, "I") != "I"})
    bR = sorted({s for _, pd in V_tr_terms for s in range(cut, n) if pd.get(s, "I") != "I"})
    tr_rho0_V = 0.0
    if V_tr_terms and bL and bR:
        start_L = bL[0]
        len_L = bL[-1] - bL[0] + 1
        start_R = bR[0] - cut
        len_R = bR[-1] - bR[0] + 1
        # Only exact contiguous boundary window (always <= 4 qubits for 1D/NN+NNN/Cluster/Ladder!)
        if len_L <= 4 and len_R <= 4:
            rho_L_b = _marginal_rho_contiguous(mps_L, start_L, len_L)
            rho_R_b = _marginal_rho_contiguous(mps_R, start_R, len_R)
            # Evaluate Tr[(rho_L_b otimes rho_R_b) V_tr] term-by-term without forming huge Kronecker matrix
            sub_L_sites = list(range(start_L, start_L + len_L))
            sub_R_sites = list(range(bR[0], bR[-1] + 1))
            for coeff, pd in V_tr_terms:
                opL = np.array([[1.0 + 0.0j]])
                for s in sub_L_sites:
                    opL = np.kron(opL, PAULI_MAT[pd.get(s, "I")])
                opR = np.array([[1.0 + 0.0j]])
                for s in sub_R_sites:
                    opR = np.kron(opR, PAULI_MAT[pd.get(s, "I")])
                valL = np.trace(rho_L_b @ opL)
                valR = np.trace(rho_R_b @ opR)
                tr_rho0_V += coeff * float(np.real(valL * valR))

    C_beta = beta * gamma_tr_0 + (logZ_L + logZ_R - logZ_H)
    B_zfree = beta * (gamma_tr_0 + tr_rho0_V)
    B_tr_norm = beta * (gamma_tr_0 + V_tr_op_norm)
    B_vol = 2.0 * min(nL, nR) * float(np.log(2.0))

    return {
        "n": n,
        "cut": cut,
        "beta": beta,
        "max_span": max_span,
        "dt": tau / n_steps,
        "n_steps": n_steps,
        "order": order,
        "chi_max": chi_max,
        "chi_cut": chi_cut,
        "logZ_H": logZ_H,
        "logZ_L": logZ_L,
        "logZ_R": logZ_R,
        "exact": ent,
        "C_beta": float(C_beta),
        "B_zfree": float(B_zfree),
        "B_tr_norm": float(B_tr_norm),
        "B_basis_tr": float(B_basis_tr),
        "B_vol": float(B_vol),
        "tr_rho0_V": float(tr_rho0_V),
        "ratio_0.5": float(C_beta / ent["0.5"]) if ent["0.5"] > 1e-12 else 1.0,
        "elapsed_full_s": float(t_full),
        "elapsed_LR_s": float(t_LR),
        "elapsed_total_s": float(time.perf_counter() - t0),
    }


def _ladder_interleaved_terms(
    terms: Sequence[Tuple[float, Dict[int, str]]], L: int
) -> List[Tuple[float, Dict[int, str]]]:
    """Remap 2xL ladder sites (top: 0..L-1, bot: L..2L-1) to interleaved order (top_x -> 2x, bot_x -> 2x+1)."""
    out = []
    for c, pd in terms:
        new_pd = {}
        for s, p in pd.items():
            if s < L:
                new_pd[2 * s] = p
            else:
                new_pd[2 * (s - L) + 1] = p
        out.append((c, new_pd))
    return out


if __name__ == "__main__":
    # Quick self-test against exact dense ED at n=8
    import sys
    sys.path.insert(0, str(__file__.rsplit("\\", 1)[0]))
    import hpc4_benchmark as hb

    for name, fn, span, dt, order in [
        ("TFIM", lambda: hb.build_tfim_chain(8), 2, 0.025, 4),
        ("XYZ_Field", lambda: hb.build_xyz_field_chain(8), 2, 0.025, 4),
        ("Rydberg", lambda: hb.build_rydberg_chain(8), 3, 0.02, 4),
        ("Cluster_3Local", lambda: hb.build_cluster_ising_3local(8), 3, 0.02, 4),
        ("Ladder_2D", lambda: hb.build_2d_ladder(8), 3, 0.04, 4),
    ]:
        blocks, W, n = fn()
        beta = 1.0
        ed = hb.evaluate_instance(blocks, W, n, beta, optimize_var=False)
        all_t = [t for blk in blocks for t in blk.pauli_terms]
        HL, HR, _, Vtr, lam_raw, _, _ = hb.split_hamiltonian(blocks, set(W), n)
        bL = sorted({s for _, pd in Vtr for s in W if pd.get(s, "I") != "I"})
        bR = sorted({s for _, pd in Vtr for s in range(n) if s not in W and pd.get(s, "I") != "I"})
        g0 = hb.certified_gamma_inf_terms(Vtr, bL, bR)
        vmat = hb.build_dense_from_terms(Vtr, bL + bR)
        ev_v = la.eigvalsh(vmat)
        vnorm = float(max(abs(ev_v[0]), abs(ev_v[-1])))
        if name == "Ladder_2D":
            L = n // 2
            all_t = _ladder_interleaved_terms(all_t, L)
            HL = _ladder_interleaved_terms(HL, L)
            HR = _ladder_interleaved_terms(HR, L)
            Vtr = _ladder_interleaved_terms(Vtr, L)
            cut = 2 * (L // 2)
        else:
            cut = n // 2
        mpo = run_mpo_instance(
            all_t, HL, HR, Vtr, g0, vnorm, beta * 5.0 * lam_raw, n, cut, beta,
            max_span=span, dt=dt, chi_max=128, svd_cutoff=1e-12, order=order,
        )
        dS = abs(mpo["exact"]["0.5"] - ed["exact"]["0.5"])
        dC = abs(mpo["C_beta"] - ed["C_beta_0"])
        dZ = abs(mpo["B_zfree"] - ed["B_cor1_zfree"])
        print(
            f"[{name:14s}] n=8 dS_1/2={dS:.2e}, dC_beta={dC:.2e}, dZ_free={dZ:.2e}, "
            f"chi_cut={mpo['chi_cut']}, t={mpo['elapsed_total_s']:.2f}s"
        )
