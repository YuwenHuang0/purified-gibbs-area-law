#!/usr/bin/env python3
"""Exact diagonalization, projective cross-norm certification, and Hamiltonian model builders.

Provides core exact-diagonalization routines, certified projective cross-norm evaluation,
spectral-width bounds, and lattice/graph Hamiltonian constructors used by the benchmark suite.
"""

from __future__ import annotations

import argparse
import csv
import json
import os
import time
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import numpy as np
from scipy import linalg as la
from scipy.optimize import minimize

# Single-qubit Pauli matrices
I2 = np.eye(2, dtype=np.complex128)
X2 = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=np.complex128)
Y2 = np.array([[0.0, -1.0j], [1.0j, 0.0]], dtype=np.complex128)
Z2 = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.complex128)
PAULI_MAT = {"I": I2, "X": X2, "Y": Y2, "Z": Z2}
PAULI_XYZ = ("X", "Y", "Z")

ALPHAS_MAIN = (0.25, 0.5, 1.0, 2.0, np.inf)
ALPHAS_BOUND = (0.5, 1.0, 2.0, np.inf)


def alpha_key(a: float) -> str:
    if np.isinf(a):
        return "inf"
    if abs(a - 0.5) < 1e-12:
        return "0.5"
    if abs(a - 1.0) < 1e-12:
        return "1.0"
    if abs(a - 2.0) < 1e-12:
        return "2.0"
    return f"{a:g}"


def pauli_tuple_key(pauli_dict: Dict[int, str], sites: Sequence[int]) -> Tuple[str, ...]:
    return tuple(pauli_dict.get(s, "I") for s in sites)


def is_real_terms(terms: Sequence[Tuple[float, Dict[int, str]]]) -> bool:
    """Return True iff every Pauli-string term contains an even number of Y operators (real matrix)."""
    for _, pd in terms:
        if sum(1 for v in pd.values() if v == "Y") % 2 == 1:
            return False
    return True


def build_dense_from_terms(terms: Sequence[Tuple[float, Dict[int, str]]], sites: Sequence[int]) -> np.ndarray:
    """Build exact 2^|sites| x 2^|sites| Hermitian matrix using O(2^k) bitmask indexing per Pauli term."""
    k = len(sites)
    dim = 1 << k
    if dim == 1:
        val = sum(c for c, pd in terms if all(pd.get(s, "I") == "I" for s in sites))
        return np.array([[val]], dtype=np.float64)
    real_only = is_real_terms(terms)
    dtype = np.float64 if real_only else np.complex128
    mat = np.zeros((dim, dim), dtype=dtype)
    rows = np.arange(dim, dtype=np.int64)
    site_bit = {s: (k - 1 - pos) for pos, s in enumerate(sites)}

    diag_acc = np.zeros(dim, dtype=np.float64)
    for coeff, pdict in terms:
        if abs(coeff) < 1e-15:
            continue
        x_mask = 0
        z_mask = 0
        n_y = 0
        for s, p in pdict.items():
            if p == "I":
                continue
            if s not in site_bit:
                raise ValueError(f"Non-identity Pauli {p} on site {s} outside sites={sites}")
            bit = 1 << site_bit[s]
            if p == "X":
                x_mask |= bit
            elif p == "Z":
                z_mask |= bit
            elif p == "Y":
                x_mask |= bit
                z_mask |= bit
                n_y += 1
        if z_mask == 0:
            signs = np.ones(dim, dtype=np.float64)
        else:
            masked = rows & z_mask
            parity = np.zeros(dim, dtype=np.int64)
            for pos in range(k):
                if (z_mask >> pos) & 1:
                    parity ^= (masked >> pos) & 1
            signs = np.where(parity == 0, 1.0, -1.0)

        if x_mask == 0:
            diag_acc += coeff * signs
        else:
            phase = (1j) ** n_y
            vals = (coeff * phase) * signs
            if real_only:
                vals = np.real(vals)
            mat[rows ^ x_mask, rows] += vals

    if np.any(diag_acc != 0.0):
        mat[rows, rows] += diag_acc
    return 0.5 * (mat + mat.conj().T)


def exact_logZ_and_spec(H_mat: np.ndarray, beta: float) -> Tuple[float, np.ndarray, np.ndarray]:
    """Return (log Z_beta(H), eigenvalues shifted by E_min, eigenvectors U)."""
    evals, evecs = la.eigh(H_mat, check_finite=False)
    e0 = float(evals[0])
    shifted = evals - e0
    weights = np.exp(-beta * shifted)
    logZ = -beta * e0 + float(np.log(np.sum(weights)))
    return logZ, shifted, evecs


def exact_purified_renyi(
    shifted_evals: np.ndarray,
    evecs: np.ndarray,
    n_sites: int,
    W_sites: Sequence[int],
    beta: float,
    alphas: Sequence[float],
) -> Dict[str, float]:
    """Exact Rényi entanglement entropies S_alpha(Psi_beta; W Wbar) via operator-Schmidt SVD."""
    W_set = set(W_sites)
    W_idx = sorted(W_sites)
    Wc_idx = [i for i in range(n_sites) if i not in W_set]
    nW = len(W_idx)
    nWc = len(Wc_idx)

    # Half-temperature Gibbs operator A_tilde = e^{-beta (H - E_0)/2}
    half_weights = np.exp(-0.5 * beta * shifted_evals)
    A_tilde = (evecs * half_weights[None, :]) @ evecs.conj().T
    Z_tilde = float(np.sum(half_weights ** 2))

    # Reshape to (2,)*2n: axes 0..n-1 are ket, axes n..2n-1 are bra
    tensor = A_tilde.reshape((2,) * (2 * n_sites))
    perm = W_idx + [i + n_sites for i in W_idx] + Wc_idx + [i + n_sites for i in Wc_idx]
    mat = tensor.transpose(perm).reshape(1 << (2 * nW), 1 << (2 * nWc))

    svals = la.svd(mat, full_matrices=False, compute_uv=False, check_finite=False)
    s_sq = svals ** 2
    Z_from_svd = float(np.sum(s_sq))
    rel_err = abs(Z_from_svd - Z_tilde) / max(Z_tilde, 1e-30)
    if rel_err > 1e-8:
        raise AssertionError(f"Operator-Schmidt trace identity failed: rel_err={rel_err}")

    probs = s_sq / Z_from_svd
    probs = probs[probs > 1e-30]
    p_max = float(np.max(probs))

    out: Dict[str, float] = {}
    for a in alphas:
        key = alpha_key(float(a))
        if np.isinf(a):
            val = -float(np.log(p_max))
        elif abs(a - 1.0) < 1e-12:
            val = -float(np.sum(probs * np.log(probs)))
        else:
            # Stable log-sum-exp style sum using p_max scaling
            scaled = (probs / p_max) ** a
            val = (a * float(np.log(p_max)) + float(np.log(np.sum(scaled)))) / (1.0 - a)
        out[key] = max(0.0, val)
    return out


@dataclass
class PhysicalBlock:
    """One physical local interaction term (for Corollary 2 & unshifted baselines)."""
    sites: Tuple[int, ...]
    pauli_terms: List[Tuple[float, Dict[int, str]]]


def split_hamiltonian(
    phys_blocks: Sequence[PhysicalBlock],
    W_set: set,
    n_sites: int,
) -> Tuple[
    List[Tuple[float, Dict[int, str]]],  # H_L terms
    List[Tuple[float, Dict[int, str]]],  # H_R terms
    List[Tuple[float, Dict[int, str]]],  # raw crossing Pauli terms V_W
    List[Tuple[float, Dict[int, str]]],  # traceless crossing Pauli terms V_W_tilde
    float,                               # lambda_H(W) across physical blocks
    float,                               # ||V_W||_infty exact
    float,                               # raw crossing gamma_infty (sum of physical block norms / SVDs)
]:
    H_L_terms: List[Tuple[float, Dict[int, str]]] = []
    H_R_terms: List[Tuple[float, Dict[int, str]]] = []
    V_raw_terms: List[Tuple[float, Dict[int, str]]] = []
    V_traceless_terms: List[Tuple[float, Dict[int, str]]] = []
    lambda_H = 0.0
    raw_gamma_sum = 0.0
    phys_crossing_blocks: List[PhysicalBlock] = []

    for blk in phys_blocks:
        in_W = any(s in W_set for s in blk.sites)
        in_Wc = any(s not in W_set for s in blk.sites)
        if in_W and not in_Wc:
            H_L_terms.extend(blk.pauli_terms)
        elif in_Wc and not in_W:
            H_R_terms.extend(blk.pauli_terms)
        elif in_W and in_Wc:
            phys_crossing_blocks.append(blk)
            blk_W_sites = tuple(sorted(s for s in blk.sites if s in W_set))
            blk_Wc_sites = tuple(sorted(s for s in blk.sites if s not in W_set))
            # Physical block operator norm (on its small support, size <= k)
            blk_mat = build_dense_from_terms(blk.pauli_terms, sorted(blk.sites))
            blk_op_norm = float(la.svd(blk_mat, compute_uv=False)[0])
            lambda_H += blk_op_norm

            # Certified projective cross norm of this physical crossing block via operator-SVD
            raw_gamma_sum += certified_gamma_inf_terms(blk.pauli_terms, blk_W_sites, blk_Wc_sites)

            for c, pdict in blk.pauli_terms:
                if abs(c) < 1e-15:
                    continue
                V_raw_terms.append((c, pdict))
                has_L = any(pdict.get(s, "I") != "I" for s in W_set)
                has_R = any(pdict.get(s, "I") != "I" for s in pdict if s not in W_set)
                if has_L and has_R:
                    V_traceless_terms.append((c, pdict))
                elif has_L:
                    H_L_terms.append((c, pdict))
                else:
                    # Pure R or identity scalar
                    if has_R:
                        H_R_terms.append((c, pdict))
                    else:
                        H_L_terms.append((c, pdict))

    # Compute exact ||V_W||_infty on the crossing support
    cross_sites = sorted({s for blk in phys_crossing_blocks for s in blk.sites})
    if cross_sites:
        V_mat = build_dense_from_terms(V_raw_terms, cross_sites)
        V_op_norm = float(la.svd(V_mat, compute_uv=False)[0])
    else:
        V_op_norm = 0.0

    return H_L_terms, H_R_terms, V_raw_terms, V_traceless_terms, lambda_H, V_op_norm, raw_gamma_sum


def _single_decomposition_gamma(
    terms: Sequence[Tuple[float, Dict[int, str]]],
    L_sites: Sequence[int],
    R_sites: Sequence[int],
) -> float:
    """Certified upper bound on gamma_infty(T) via exact SVD in orthonormal Pauli basis."""
    if not terms:
        return 0.0
    # Aggregate coefficients by (key_L, key_R)
    agg: Dict[Tuple[Tuple[str, ...], Tuple[str, ...]], float] = {}
    tail_l1 = 0.0
    for c, pdict in terms:
        if abs(c) <= 1e-15:
            tail_l1 += abs(c)
            continue
        kL = pauli_tuple_key(pdict, L_sites)
        kR = pauli_tuple_key(pdict, R_sites)
        agg[(kL, kR)] = agg.get((kL, kR), 0.0) + c

    # Filter tiny entries while retaining their exact L1 triangle-inequality upper bound
    tail_l1 += sum(abs(v) for v in agg.values() if abs(v) <= 1e-15)
    keys_L = sorted({kL for (kL, kR), v in agg.items() if abs(v) > 1e-15})
    keys_R = sorted({kR for (kL, kR), v in agg.items() if abs(v) > 1e-15})
    if not keys_L or not keys_R:
        return float(tail_l1)

    idxL = {k: i for i, k in enumerate(keys_L)}
    idxR = {k: j for j, k in enumerate(keys_R)}
    C = np.zeros((len(keys_L), len(keys_R)), dtype=np.float64)
    for (kL, kR), v in agg.items():
        if abs(v) > 1e-15:
            C[idxL[kL], idxR[kR]] = v

    # Matrix SVD C = U S V^T gives exact reconstruction T = sum_r S[r] X_r \otimes Y_r!
    U, svals, Vt = np.linalg.svd(C, full_matrices=False)

    # Prebuild matrices for each Pauli key on active sites only
    def key_op_norm(vec: np.ndarray, keys: List[Tuple[str, ...]], sites: Sequence[int]) -> float:
        dropped = sum(abs(float(vec[idx])) for idx in range(len(vec)) if abs(vec[idx]) <= 1e-15)
        active_pos = [
            pos for pos in range(len(sites))
            if any(keys[idx][pos] != "I" and abs(vec[idx]) > 1e-15 for idx in range(len(keys)))
        ]
        if not active_pos:
            kept_sum = sum(float(vec[idx]) for idx in range(len(vec)) if abs(vec[idx]) > 1e-15)
            return abs(kept_sum) + dropped
        sub_dim = 1 << len(active_pos)
        mat = np.zeros((sub_dim, sub_dim), dtype=np.complex128)
        for idx, coeff in enumerate(vec):
            if abs(coeff) <= 1e-15:
                continue
            op = np.array([[1.0 + 0.0j]], dtype=np.complex128)
            k = keys[idx]
            for pos in active_pos:
                op = np.kron(op, PAULI_MAT[k[pos]])
            mat += coeff * op
        return float(la.svd(mat, full_matrices=False, compute_uv=False)[0]) + dropped

    total = float(tail_l1)
    max_sv_factor = float(np.sqrt(len(keys_L) * len(keys_R)))
    for r, sv in enumerate(svals):
        if sv <= 1e-15:
            total += float(sv) * max_sv_factor
            continue
        norm_X = key_op_norm(U[:, r], keys_L, L_sites)
        norm_Y = key_op_norm(Vt[r, :], keys_R, R_sites)
        total += float(sv) * norm_X * norm_Y
    return total


def certified_gamma_inf_terms(
    terms: Sequence[Tuple[float, Dict[int, str]]],
    L_sites: Sequence[int],
    R_sites: Sequence[int],
) -> float:
    """Best certified gamma_infty upper bound over global Pauli-SVD and vertex-grouped decompositions."""
    if not terms:
        return 0.0
    candidates = [_single_decomposition_gamma(terms, L_sites, R_sites)]

    # Vertex-grouped on left boundary sites
    active_L = sorted({s for _, pd in terms for s in L_sites if pd.get(s, "I") != "I"})
    if len(active_L) > 1:
        buckets_L: Dict[int, List[Tuple[float, Dict[int, str]]]] = {s: [] for s in active_L}
        rest_L: List[Tuple[float, Dict[int, str]]] = []
        for c, pd in terms:
            hit = [s for s in active_L if pd.get(s, "I") != "I"]
            if len(hit) == 1:
                buckets_L[hit[0]].append((c, pd))
            else:
                rest_L.append((c, pd))
        g_left = _single_decomposition_gamma(rest_L, L_sites, R_sites) + sum(
            _single_decomposition_gamma(bterms, L_sites, R_sites) for bterms in buckets_L.values()
        )
        candidates.append(g_left)

    # Vertex-grouped on right boundary sites
    active_R = sorted({s for _, pd in terms for s in R_sites if pd.get(s, "I") != "I"})
    if len(active_R) > 1:
        buckets_R: Dict[int, List[Tuple[float, Dict[int, str]]]] = {s: [] for s in active_R}
        rest_R: List[Tuple[float, Dict[int, str]]] = []
        for c, pd in terms:
            hit = [s for s in active_R if pd.get(s, "I") != "I"]
            if len(hit) == 1:
                buckets_R[hit[0]].append((c, pd))
            else:
                rest_R.append((c, pd))
        g_right = _single_decomposition_gamma(rest_R, L_sites, R_sites) + sum(
            _single_decomposition_gamma(bterms, L_sites, R_sites) for bterms in buckets_R.values()
        )
        candidates.append(g_right)

    # Edge-level Pauli-sum bound (fallback)
    candidates.append(sum(abs(c) for c, _ in terms))
    return float(min(candidates))


def evaluate_instance(
    phys_blocks: Sequence[PhysicalBlock],
    W_sites: Sequence[int],
    n_sites: int,
    beta: float,
    optimize_var: bool = True,
) -> Dict[str, object]:
    """Compute exact entropies, all baselines, and certified variational bounds for one instance."""
    W_idx = sorted(W_sites)
    W_set = set(W_idx)
    Wc_idx = [i for i in range(n_sites) if i not in W_set]

    all_terms = [t for blk in phys_blocks for t in blk.pauli_terms]
    H_full = build_dense_from_terms(all_terms, list(range(n_sites)))
    logZ_H, shifted_H, evecs_H = exact_logZ_and_spec(H_full, beta)
    exact_ent = exact_purified_renyi(shifted_H, evecs_H, n_sites, W_idx, beta, ALPHAS_MAIN)

    H_L_terms, H_R_terms, V_raw_terms, V_tr_terms, lambda_H, V_op_norm, raw_gamma_sum = split_hamiltonian(
        phys_blocks, W_set, n_sites
    )

    # Infer max locality k of physical blocks
    k_loc = max((len(blk.sites) for blk in phys_blocks), default=1)
    c_2k = float(2 ** (2 * (k_loc // 2)))

    # Global norm baseline: 2*beta*||H - (Tr(H)/2^n)I||_infty via shifted_H eigenvalues
    shifted_centered = shifted_H - float(np.mean(shifted_H))
    global_op_norm = float(max(abs(shifted_centered[0]), abs(shifted_centered[-1])))
    # Hilbert-space volume ceiling, closed-form basis bound, and unshifted norm baseline
    B_vol = 2.0 * min(len(W_idx), len(Wc_idx)) * float(np.log(2.0))
    B_basis = beta * (c_2k + 1.0) * lambda_H
    B_naive_norm = beta * (raw_gamma_sum + V_op_norm)

    # Unshifted H_0 = H_L + H_R log Z ratio
    HL_raw = build_dense_from_terms(H_L_terms, W_idx)
    HR_raw = build_dense_from_terms(H_R_terms, Wc_idx)
    logZ_HL_raw, _, _ = exact_logZ_and_spec(HL_raw, beta)
    logZ_HR_raw, _, _ = exact_logZ_and_spec(HR_raw, beta)
    Z_ratio_raw = logZ_HL_raw + logZ_HR_raw - logZ_H

    bL = sorted({s for _, pd in V_tr_terms for s in W_idx if pd.get(s, "I") != "I"})
    bR = sorted({s for _, pd in V_tr_terms for s in Wc_idx if pd.get(s, "I") != "I"})
    gamma_tr_0 = certified_gamma_inf_terms(V_tr_terms, bL, bR)

    # Boundary Hilbert space for Delta_lambda(W) and traceless operator norm
    b_all = bL + bR
    if b_all:
        V_tr_bmat = build_dense_from_terms(V_tr_terms, b_all)
        ev_tr0 = la.eigvalsh(V_tr_bmat)
        delta_lambda_0 = float(ev_tr0[-1] - ev_tr0[0])
        V_tr_op_norm = float(max(abs(ev_tr0[0]), abs(ev_tr0[-1])))
    else:
        V_tr_bmat = np.zeros((1, 1), dtype=np.float64)
        delta_lambda_0 = 0.0
        V_tr_op_norm = 0.0

    # Step S1: Operator-SVD norm bound without Z-cancellation (uses traceless ||V_tr||_infty)
    B_S1_svd_norm = beta * (gamma_tr_0 + V_tr_op_norm)
    # Step S2: Add Z_ratio with traceless split (K_0 = H_L + H_R from traceless split)
    C_beta_0 = beta * gamma_tr_0 + Z_ratio_raw

    # Single-site boundary Pauli operators on bL (in W_idx) and bR (in Wc_idx), and on b_all
    delta_L_ops_W = []
    delta_L_ops_b = []
    for s in bL:
        for ax in PAULI_XYZ:
            t_list = [(1.0, {s: ax})]
            delta_L_ops_W.append((s, ax, build_dense_from_terms(t_list, W_idx)))
            delta_L_ops_b.append(build_dense_from_terms(t_list, b_all))
    delta_R_ops_Wc = []
    delta_R_ops_b = []
    for s in bR:
        for ax in PAULI_XYZ:
            t_list = [(1.0, {s: ax})]
            delta_R_ops_Wc.append((s, ax, build_dense_from_terms(t_list, Wc_idx)))
            delta_R_ops_b.append(build_dense_from_terms(t_list, b_all))

    # Optimize C_beta over boundary fields if requested (usually theta=0 already optimal for traceless, check to certify!)
    C_beta_opt = C_beta_0
    delta_lambda_opt = delta_lambda_0

    if optimize_var and (delta_L_ops_b or delta_R_ops_b):
        nL_p = len(delta_L_ops_W)
        nR_p = len(delta_R_ops_Wc)
        n_tot_p = nL_p + nR_p

        def spec_obj(theta: np.ndarray) -> float:
            W_b = V_tr_bmat.astype(np.complex128, copy=True)
            for i in range(nL_p):
                if abs(theta[i]) > 1e-12:
                    W_b -= theta[i] * delta_L_ops_b[i]
            for j in range(nR_p):
                if abs(theta[nL_p + j]) > 1e-12:
                    W_b -= theta[nL_p + j] * delta_R_ops_b[j]
            ev = la.eigvalsh(W_b, check_finite=False)
            return float(ev[-1] - ev[0])

        maxfev_spec = 60 if len(b_all) >= 8 else 120
        res_spec = minimize(
            spec_obj,
            np.zeros(n_tot_p, dtype=np.float64),
            method="Powell",
            options={"maxfev": maxfev_spec, "ftol": 1e-3, "xtol": 1e-3},
        )
        if res_spec.fun < delta_lambda_opt - 1e-9:
            delta_lambda_opt = float(res_spec.fun)

        # Also optimize C_beta over boundary single-site fields
        def cbeta_obj(theta: np.ndarray) -> float:
            dKL = np.zeros(HL_raw.shape, dtype=np.complex128)
            dKR = np.zeros(HR_raw.shape, dtype=np.complex128)
            extra_terms: List[Tuple[float, Dict[int, str]]] = list(V_tr_terms)
            for i, (s, ax, mat_w) in enumerate(delta_L_ops_W):
                if abs(theta[i]) > 1e-10:
                    dKL += theta[i] * mat_w
                    extra_terms.append((-float(theta[i]), {s: ax}))
            for j, (s, ax, mat_wc) in enumerate(delta_R_ops_Wc):
                val = theta[nL_p + j]
                if abs(val) > 1e-10:
                    dKR += val * mat_wc
                    extra_terms.append((-float(val), {s: ax}))
            H_L_c = HL_raw + (np.real(dKL) if HL_raw.dtype == np.float64 and np.allclose(dKL.imag, 0) else dKL)
            H_R_c = HR_raw + (np.real(dKR) if HR_raw.dtype == np.float64 and np.allclose(dKR.imag, 0) else dKR)
            lzL, _, _ = exact_logZ_and_spec(H_L_c, beta)
            lzR, _, _ = exact_logZ_and_spec(H_R_c, beta)
            g_val = certified_gamma_inf_terms(extra_terms, bL, bR)
            return beta * g_val + (lzL + lzR - logZ_H)

        maxfev_cb = 40 if len(b_all) >= 8 else 80
        res_cb = minimize(
            cbeta_obj,
            np.zeros(n_tot_p, dtype=np.float64),
            method="Powell",
            options={"maxfev": maxfev_cb, "ftol": 1e-3, "xtol": 1e-3},
        )
        if res_cb.fun < C_beta_opt - 1e-9:
            C_beta_opt = float(res_cb.fun)

    # Also test Corollary 1 Z-free bound at traceless split: beta * (gamma_tr_0 + Tr(rho_0 V_tr))
    eval_L, u_L = la.eigh(HL_raw)
    eval_R, u_R = la.eigh(HR_raw)
    w_L = np.exp(-beta * (eval_L - eval_L[0]))
    w_R = np.exp(-beta * (eval_R - eval_R[0]))
    rho_L0 = (u_L * (w_L / np.sum(w_L))[None, :]) @ u_L.conj().T
    rho_R0 = (u_R * (w_R / np.sum(w_R))[None, :]) @ u_R.conj().T

    def partial_trace_to(rho: np.ndarray, full_sites: Sequence[int], keep_sites: Sequence[int]) -> np.ndarray:
        if not keep_sites:
            return np.array([[1.0 + 0.0j]])
        k_full = len(full_sites)
        keep_pos = [full_sites.index(s) for s in keep_sites]
        trace_pos = [i for i in range(k_full) if i not in keep_pos]
        t = rho.reshape((2,) * (2 * k_full))
        # Contract trace_pos pairs iteratively
        offset = k_full
        for p in sorted(trace_pos, reverse=True):
            t = np.trace(t, axis1=p, axis2=p + offset)
            offset -= 1
        k_keep = len(keep_sites)
        # Remaining ket axes correspond to sorted keep_pos; permute to match keep_sites order
        sorted_keep = sorted(keep_pos)
        order = [sorted_keep.index(p) for p in keep_pos]
        perm = order + [o + k_keep for o in order]
        return t.transpose(perm).reshape(1 << k_keep, 1 << k_keep)

    if V_tr_terms:
        rho_bL = partial_trace_to(rho_L0, W_idx, bL)
        rho_bR = partial_trace_to(rho_R0, Wc_idx, bR)
        rho_b_prod = np.kron(rho_bL, rho_bR)
        tr_rho0_V = float(np.real(np.trace(rho_b_prod @ V_tr_bmat)))
    else:
        tr_rho0_V = 0.0
    B_cor1_zfree = beta * (gamma_tr_0 + tr_rho0_V)

    # Assemble bounds for each alpha in ALPHAS_BOUND
    ours_proj: Dict[str, float] = {}
    ours_spec: Dict[str, float] = {}
    ours_best: Dict[str, float] = {}
    for a in ALPHAS_BOUND:
        key = alpha_key(float(a))
        ours_proj[key] = C_beta_opt
        if a > 1.0:
            pref = 0.5 if np.isinf(a) else (0.5 * a / (a - 1.0))
            ours_spec[key] = pref * beta * delta_lambda_opt
            ours_best[key] = min(C_beta_opt, ours_spec[key])
        else:
            ours_spec[key] = np.nan
            ours_best[key] = C_beta_opt

        # Rigorous theorem certification assertion
        if ours_best[key] + 1e-8 < exact_ent[key]:
            raise AssertionError(
                f"Bound violation at alpha={key}: bound={ours_best[key]} < exact={exact_ent[key]}"
            )

    return {
        "exact": exact_ent,
        "B_vol": B_vol,
        "B_global": 2.0 * beta * global_op_norm,
        "B_basis": B_basis,
        "B_naive_norm": B_naive_norm,
        "B_S1_svd_norm": B_S1_svd_norm,
        "B_cor1_zfree": B_cor1_zfree,
        "C_beta_0": C_beta_0,
        "C_beta_opt": C_beta_opt,
        "delta_lambda_0": delta_lambda_0,
        "delta_lambda_opt": delta_lambda_opt,
        "lambda_H": lambda_H,
        "V_op_norm": V_op_norm,
        "ours_proj": ours_proj,
        "ours_spec": ours_spec,
        "ours_best": ours_best,
    }


# ---------------------------------------------------------------------------
# Hamiltonian model builders (returning (phys_blocks, W_sites, n_sites))
# ---------------------------------------------------------------------------

def edge_heisenberg_block(i: int, j: int, jx: float, jy: float, jz: float) -> PhysicalBlock:
    terms = []
    if abs(jx) > 1e-15:
        terms.append((jx, {i: "X", j: "X"}))
    if abs(jy) > 1e-15:
        terms.append((jy, {i: "Y", j: "Y"}))
    if abs(jz) > 1e-15:
        terms.append((jz, {i: "Z", j: "Z"}))
    return PhysicalBlock((i, j), terms)


def field_block(i: int, hx: float = 0.0, hy: float = 0.0, hz: float = 0.0) -> PhysicalBlock:
    terms = []
    if abs(hx) > 1e-15:
        terms.append((hx, {i: "X"}))
    if abs(hy) > 1e-15:
        terms.append((hy, {i: "Y"}))
    if abs(hz) > 1e-15:
        terms.append((hz, {i: "Z"}))
    return PhysicalBlock((i,), terms)


def rydberg_pair_block(i: int, j: int, u_ij: float) -> PhysicalBlock:
    # u_ij * n_i n_j = (u_ij / 4) * (I - Z_i - Z_j + Z_i Z_j)
    c = 0.25 * u_ij
    terms = [(c, {}), (-c, {i: "Z"}), (-c, {j: "Z"}), (c, {i: "Z", j: "Z"})]
    return PhysicalBlock((i, j), terms)


def build_tfim_chain(n: int, J: float = 1.0, hx: float = 1.0) -> Tuple[List[PhysicalBlock], List[int], int]:
    blocks = [PhysicalBlock((i, i + 1), [(-J, {i: "Z", i + 1: "Z"})]) for i in range(n - 1)]
    blocks.extend(field_block(i, hx=-hx) for i in range(n))
    return blocks, list(range(n // 2)), n


def build_xyz_field_chain(
    n: int, jx: float = 0.8, jy: float = 0.5, jz: float = 1.0, hx: float = 0.5, hz: float = 0.3
) -> Tuple[List[PhysicalBlock], List[int], int]:
    blocks = [edge_heisenberg_block(i, i + 1, jx, jy, jz) for i in range(n - 1)]
    blocks.extend(field_block(i, hx=hx, hz=hz) for i in range(n))
    return blocks, list(range(n // 2)), n


def build_2d_ladder(n: int, jx: float = 0.6, jy: float = 0.6, jz: float = 0.6, hz: float = 0.2) -> Tuple[List[PhysicalBlock], List[int], int]:
    assert n % 2 == 0
    L = n // 2
    blocks: List[PhysicalBlock] = []
    # Top row: 0..L-1, Bottom row: L..2L-1; cut vertically at middle: W = top[:L//2] + bot[:L//2]
    for x in range(L - 1):
        blocks.append(edge_heisenberg_block(x, x + 1, jx, jy, jz))
        blocks.append(edge_heisenberg_block(L + x, L + x + 1, jx, jy, jz))
    for x in range(L):
        blocks.append(edge_heisenberg_block(x, L + x, jx, jy, jz))
    blocks.extend(field_block(i, hz=hz) for i in range(n))
    W_sites = list(range(L // 2)) + list(range(L, L + L // 2))
    return blocks, W_sites, n


def build_rydberg_chain(
    n: int, omega: float = 1.0, delta: float = 1.1, u1: float = 1.6, u2: float = 0.2
) -> Tuple[List[PhysicalBlock], List[int], int]:
    blocks: List[PhysicalBlock] = []
    for i in range(n):
        # (omega/2) X_i - delta n_i = (omega/2) X_i + (delta/2) Z_i - delta/2 I
        blocks.append(
            PhysicalBlock(
                (i,),
                [(0.5 * omega, {i: "X"}), (0.5 * delta, {i: "Z"}), (-0.5 * delta, {})],
            )
        )
    for i in range(n - 1):
        blocks.append(rydberg_pair_block(i, i + 1, u1))
    for i in range(n - 2):
        blocks.append(rydberg_pair_block(i, i + 2, u2))
    return blocks, list(range(n // 2)), n


def build_mbl_heisenberg(n: int, seed: int, dis: float = 2.5) -> Tuple[List[PhysicalBlock], List[int], int]:
    rng = np.random.default_rng(seed)
    blocks = [edge_heisenberg_block(i, i + 1, 0.5, 0.5, 0.6) for i in range(n - 1)]
    hz_vals = rng.uniform(-dis, dis, size=n)
    for i in range(n):
        blocks.append(field_block(i, hx=0.25, hz=float(hz_vals[i])))
    return blocks, list(range(n // 2)), n


def build_cluster_ising_3local(n: int) -> Tuple[List[PhysicalBlock], List[int], int]:
    blocks: List[PhysicalBlock] = []
    for i in range(1, n - 1):
        blocks.append(PhysicalBlock((i - 1, i, i + 1), [(-0.8, {i - 1: "Z", i: "X", i + 1: "Z"})]))
    for i in range(n - 1):
        blocks.append(PhysicalBlock((i, i + 1), [(-0.35, {i: "Z", i + 1: "Z"})]))
    for i in range(n):
        blocks.append(field_block(i, hx=-0.45))
    return blocks, list(range(n // 2)), n


def build_tree_hamiltonian(n: int, seed: int) -> Tuple[List[PhysicalBlock], List[int], int]:
    """Balanced binary/branching tree on n sites with bridge cut separating root's left subtree."""
    rng = np.random.default_rng(seed)
    edges = [( (i - 1) // 2, i ) for i in range(1, n)]
    # Subtree rooted at 1 forms W (for n=12, subtree at 1 has {1,3,4,7,8,9,10} -> size 7, or subtree at 2 has {2,5,6,11} -> size 4)
    # Better: attach two trees of size n//2 across one bridge edge (n//2 - 1, n//2)
    half = n // 2
    edges = []
    for i in range(1, half):
        edges.append(((i - 1) // 2, i))
    for i in range(1, n - half):
        edges.append((half + (i - 1) // 2, half + i))
    edges.append((0, half))  # single bridge edge crossing W | W^c
    blocks = []
    for u, v in edges:
        jx, jy, jz = rng.normal(0.0, 0.45, size=3)
        h_e = edge_heisenberg_block(u, v, float(jx), float(jy), float(jz))
        blocks.append(h_e)
    for i in range(n):
        hx, hy, hz = rng.normal(0.0, 0.4, size=3)
        blocks.append(field_block(i, float(hx), float(hy), float(hz)))
    return blocks, list(range(half)), n


def min_bisection_3regular(n: int, rng: np.random.Generator) -> Tuple[List[Tuple[int, int]], List[int]]:
    """Construct random 3-regular simple graph on n (even) nodes and find a balanced low-crossing bisection."""
    while True:
        stubs = np.repeat(np.arange(n), 3)
        rng.shuffle(stubs)
        edges = set()
        ok = True
        for i in range(0, len(stubs), 2):
            u, v = int(stubs[i]), int(stubs[i + 1])
            if u == v:
                ok = False
                break
            e = (min(u, v), max(u, v))
            if e in edges:
                ok = False
                break
            edges.add(e)
        if ok:
            edge_list = sorted(edges)
            break

    # Find low-crossing balanced cut (exact over all n C (n/2) for n<=12)
    from itertools import combinations
    best_W = list(range(n // 2))
    best_cut = len(edge_list) + 1
    if n <= 12:
        for comb in combinations(range(1, n), n // 2 - 1):
            W = {0, *comb}
            cut = sum(1 for u, v in edge_list if (u in W) != (v in W))
            if cut < best_cut:
                best_cut = cut
                best_W = sorted(W)
                if cut <= 2:
                    break
    return edge_list, best_W


def build_random_graph_model(
    n: int, topo: str, seed: int
) -> Tuple[List[PhysicalBlock], List[int], int]:
    rng = np.random.default_rng(seed)
    if topo == "1D_Chain":
        edges = [(i, i + 1) for i in range(n - 1)]
        W_sites = list(range(n // 2))
    elif topo == "2D_Grid":
        assert n in (10, 12)
        L = n // 2
        edges = [(x, x + 1) for x in range(L - 1)] + [(L + x, L + x + 1) for x in range(L - 1)] + [(x, L + x) for x in range(L)]
        W_sites = list(range(L // 2)) + list(range(L, L + L // 2))
    elif topo == "Tree":
        half = n // 2
        edges = [((i - 1) // 2, i) for i in range(1, half)] + [(half + (i - 1) // 2, half + i) for i in range(1, n - half)] + [(0, half)]
        W_sites = list(range(half))
    elif topo == "3Reg_Expander":
        edges, W_sites = min_bisection_3regular(n, rng)
    elif topo == "Erdos_Renyi":
        edges = []
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < 0.30:
                    edges.append((u, v))
        if not any((u < n // 2) != (v < n // 2) for u, v in edges):
            edges.append((0, n // 2))
        W_sites = list(range(n // 2))
    else:
        raise ValueError(f"Unknown topo {topo}")

    blocks: List[PhysicalBlock] = []
    for u, v in edges:
        jx, jy, jz = rng.normal(0.0, 0.45, size=3)
        blocks.append(edge_heisenberg_block(u, v, float(jx), float(jy), float(jz)))
    for i in range(n):
        hx, hy, hz = rng.normal(0.0, 0.4, size=3)
        blocks.append(field_block(i, float(hx), float(hy), float(hz)))
    return blocks, W_sites, n


# ---------------------------------------------------------------------------
# Worker task dispatchers
# ---------------------------------------------------------------------------

def _run_named_task(task: Tuple[str, dict]) -> dict:
    kind, params = task
    t0 = time.perf_counter()
    if kind == "fixed_model":
        model = params["model"]
        n = params["n"]
        beta = params["beta"]
        opt = params.get("optimize_var", True)
        if model == "TFIM":
            blocks, W, n = build_tfim_chain(n)
        elif model == "XYZ_Field":
            blocks, W, n = build_xyz_field_chain(n)
        elif model == "Ladder_2D":
            blocks, W, n = build_2d_ladder(n)
        elif model == "Rydberg":
            blocks, W, n = build_rydberg_chain(n)
        elif model == "Cluster_3Local":
            blocks, W, n = build_cluster_ising_3local(n)
        elif model == "Isotropic_Ladder":
            blocks, W, n = build_2d_ladder(n, jx=0.5, jy=0.5, jz=0.5, hz=0.0)
        else:
            raise ValueError(model)
        res = evaluate_instance(blocks, W, n, beta, optimize_var=opt)
    elif kind == "seeded_model":
        model = params["model"]
        n = params["n"]
        beta = params["beta"]
        seed = params["seed"]
        opt = params.get("optimize_var", True)
        if model == "MBL_Heisenberg":
            blocks, W, n = build_mbl_heisenberg(n, seed=seed)
        elif model == "Tree":
            if params.get("exp") == "exp5":
                blocks, W, n = build_random_graph_model(n, "Tree", seed=seed)
            else:
                blocks, W, n = build_tree_hamiltonian(n, seed=seed)
        elif model == "3Reg_Expander":
            blocks, W, n = build_random_graph_model(n, "3Reg_Expander", seed=seed)
        else:
            blocks, W, n = build_random_graph_model(n, model, seed=seed)
        res = evaluate_instance(blocks, W, n, beta, optimize_var=opt)
    else:
        raise ValueError(kind)

    res["elapsed_s"] = time.perf_counter() - t0
    res["params"] = params
    return res


def _run_alpha_sweep_task(task: dict) -> dict:
    """Detailed fine alpha sweep at n=12 on a specified model."""
    model = task["model"]
    n = task["n"]
    beta = task["beta"]
    alphas = task["alphas"]
    if model == "Isotropic_Ladder":
        blocks, W, n = build_2d_ladder(n, jx=0.5, jy=0.5, jz=0.5, hz=0.0)
    elif model == "XYZ_Field":
        blocks, W, n = build_xyz_field_chain(n)
    else:
        blocks, W, n = build_rydberg_chain(n)

    all_terms = [t for blk in blocks for t in blk.pauli_terms]
    H_full = build_dense_from_terms(all_terms, list(range(n)))
    _, shifted_H, evecs_H = exact_logZ_and_spec(H_full, beta)
    exact_map = exact_purified_renyi(shifted_H, evecs_H, n, W, beta, alphas)
    base_res = evaluate_instance(blocks, W, n, beta, optimize_var=True)
    return {
        "model": model,
        "n": n,
        "beta": beta,
        "alphas": [alpha_key(float(a)) for a in alphas],
        "exact_by_alpha": exact_map,
        "C_beta_opt": base_res["C_beta_opt"],
        "delta_lambda_opt": base_res["delta_lambda_opt"],
        "B_basis": base_res["B_basis"],
        "B_naive_norm": base_res["B_naive_norm"],
        "B_vol": base_res["B_vol"],
    }


def aggregate_records(records: Sequence[dict]) -> dict:
    """Compute summary statistics (mean, std, median, Q25, Q75, max) across realizations."""
    out: dict = {"n_instances": len(records), "exact": {}, "ours_best": {}, "ratio": {}}
    for key in ("0.5", "1.0", "2.0", "inf"):
        ex = np.array([r["exact"][key] for r in records])
        bd = np.array([r["ours_best"][key] for r in records])
        rt = np.where(ex > 1e-12, bd / ex, 1.0)
        out["exact"][key] = {"mean": float(np.mean(ex)), "std": float(np.std(ex))}
        out["ours_best"][key] = {"mean": float(np.mean(bd)), "std": float(np.std(bd))}
        out["ratio"][key] = {
            "mean": float(np.mean(rt)),
            "median": float(np.median(rt)),
            "q25": float(np.percentile(rt, 25)),
            "q75": float(np.percentile(rt, 75)),
            "max": float(np.max(rt)),
        }
    for col in ("B_vol", "B_global", "B_basis", "B_naive_norm", "B_S1_svd_norm", "B_cor1_zfree", "C_beta_opt", "delta_lambda_opt", "lambda_H"):
        vals = np.array([r[col] for r in records])
        out[col] = {"mean": float(np.mean(vals)), "std": float(np.std(vals))}
    return out


def run_exp1_phase(workers: int, out_dir: Path, dry_run: bool = False) -> dict:
    t_start = time.perf_counter()
    n_site = 4 if dry_run else 12
    n_seeds = 2 if dry_run else 30
    exp1_tasks: List[Tuple[str, dict]] = []
    for beta in (0.8, 1.5):
        for model in ("TFIM", "XYZ_Field", "Ladder_2D", "Rydberg", "Cluster_3Local"):
            exp1_tasks.append(("fixed_model", {"exp": "exp1", "model": model, "n": n_site, "beta": beta}))
        for model, base_seed in (("MBL_Heisenberg", 1000), ("Tree", 2000), ("3Reg_Expander", 3000)):
            for s in range(n_seeds):
                exp1_tasks.append(("seeded_model", {"exp": "exp1", "model": model, "n": n_site, "beta": beta, "seed": base_seed + s}))

    with ProcessPoolExecutor(max_workers=workers) as pool:
        exp1_raw = list(pool.map(_run_named_task, exp1_tasks))

    exp1_summary: dict = {}
    for beta in (0.8, 1.5):
        bkey = f"beta_{beta:g}"
        exp1_summary[bkey] = {}
        for model in ("TFIM", "XYZ_Field", "Ladder_2D", "Rydberg", "Cluster_3Local", "MBL_Heisenberg", "Tree", "3Reg_Expander"):
            recs = [r for r in exp1_raw if r["params"]["beta"] == beta and r["params"]["model"] == model]
            exp1_summary[bkey][model] = aggregate_records(recs)

    elapsed = time.perf_counter() - t_start
    payload = {"exp1_models": exp1_summary, "n_runs": len(exp1_raw), "elapsed_s": elapsed}
    (out_dir / "part_exp1.json").write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"[Exp 1] Done {len(exp1_raw)} runs in {elapsed:.1f}s", flush=True)
    return payload


def run_exp2345_phase(workers: int, out_dir: Path, dry_run: bool = False) -> dict:
    t_start = time.perf_counter()
    n_hi = 4 if dry_run else 12
    n_list = (4,) if dry_run else (4, 6, 8, 10, 12)
    n_betas = 3 if dry_run else 20
    n_exp4_seeds = 2 if dry_run else 20
    n_exp5_per_topo = 2 if dry_run else 100
    n_exp5_site = 4 if dry_run else 10

    with ProcessPoolExecutor(max_workers=workers) as pool:
        # Exp 2 (n <= 12)
        exp2_tasks = [
            ("fixed_model", {"exp": "exp2", "model": model, "n": n, "beta": 1.0})
            for model in ("TFIM", "XYZ_Field", "Ladder_2D", "Rydberg")
            for n in n_list
        ]
        exp2_raw = list(pool.map(_run_named_task, exp2_tasks))
        print(f"[Exp 2 (n<=12)] Done {len(exp2_raw)} runs at {time.perf_counter() - t_start:.1f}s", flush=True)

        # Exp 3: Temperature sweep & Rényi order sweep
        betas = np.linspace(0.05, 3.0, n_betas)
        exp3_temp_tasks = [
            ("fixed_model", {"exp": "exp3_temp", "model": model, "n": n_hi, "beta": float(b)})
            for model in ("XYZ_Field", "Rydberg", "Isotropic_Ladder")
            for b in betas
        ]
        exp3_temp_raw = list(pool.map(_run_named_task, exp3_temp_tasks))

        alphas_fine = list(np.linspace(0.20, 0.90, 8)) + [1.0] + list(np.linspace(1.15, 8.0, 15)) + [np.inf]
        exp3_alpha_tasks = [
            {"model": model, "n": n_hi, "beta": 1.5, "alphas": alphas_fine}
            for model in ("Isotropic_Ladder", "XYZ_Field", "Rydberg")
        ]
        exp3_alpha_raw = list(pool.map(_run_alpha_sweep_task, exp3_alpha_tasks))
        print(f"[Exp 3] Done sweeps at {time.perf_counter() - t_start:.1f}s", flush=True)

        # Exp 4: 4-step Ablation
        exp4_tasks = [
            ("fixed_model", {"exp": "exp4", "model": model, "n": n_hi, "beta": 1.0})
            for model in ("TFIM", "XYZ_Field", "Ladder_2D", "Rydberg", "Cluster_3Local")
        ]
        for model, base_seed in (("MBL_Heisenberg", 4000), ("Tree", 5000), ("3Reg_Expander", 6000)):
            for s in range(n_exp4_seeds):
                exp4_tasks.append(("seeded_model", {"exp": "exp4", "model": model, "n": n_hi, "beta": 1.0, "seed": base_seed + s}))
        exp4_raw = list(pool.map(_run_named_task, exp4_tasks))
        exp4_summary = {
            model: aggregate_records([r for r in exp4_raw if r["params"]["model"] == model])
            for model in ("TFIM", "XYZ_Field", "Ladder_2D", "Rydberg", "Cluster_3Local", "MBL_Heisenberg", "Tree", "3Reg_Expander")
        }
        print(f"[Exp 4] Done ablation at {time.perf_counter() - t_start:.1f}s", flush=True)

        # Exp 5: 500 Random Quantum Systems across 5 Graph Topologies
        rng5 = np.random.default_rng(202701)
        topos = ("1D_Chain", "2D_Grid", "Tree", "3Reg_Expander", "Erdos_Renyi")
        exp5_tasks = []
        for t_idx, topo in enumerate(topos):
            topo_n = (6 if topo == "2D_Grid" else n_exp5_site) if dry_run else n_exp5_site
            if dry_run and topo == "2D_Grid":
                # Keep dry_run Grid at 10 only if build_random_graph_model requires 10 or 12
                topo_n = 10
            for inst in range(n_exp5_per_topo):
                b = float(rng5.uniform(0.3, 1.8))
                exp5_tasks.append(("seeded_model", {"exp": "exp5", "model": topo, "n": topo_n, "beta": b, "seed": 70000 + 1000 * t_idx + inst}))
        exp5_raw = list(pool.map(_run_named_task, exp5_tasks))
        exp5_summary = {
            topo: aggregate_records([r for r in exp5_raw if r["params"]["model"] == topo])
            for topo in topos
        }
        print(f"[Exp 5] Done {len(exp5_raw)} random systems at {time.perf_counter() - t_start:.1f}s", flush=True)

    elapsed = time.perf_counter() - t_start
    payload = {
        "exp2_scaling_upto12": exp2_raw,
        "exp3_temp_sweep": exp3_temp_raw,
        "exp3_alpha_sweep": exp3_alpha_raw,
        "exp4_ablation": exp4_summary,
        "exp5_random_500_records": exp5_raw,
        "exp5_summary": exp5_summary,
        "elapsed_s": elapsed,
    }
    (out_dir / "part_exp2345.json").write_text(json.dumps(payload, indent=2), encoding="utf-8")
    return payload


def run_n14_phase(workers: int, out_dir: Path, dry_run: bool = False) -> dict:
    t0 = time.perf_counter()
    n_target = 6 if dry_run else 14
    tasks = [
        ("fixed_model", {"exp": "exp2", "model": model, "n": n_target, "beta": 1.0})
        for model in ("TFIM", "XYZ_Field", "Ladder_2D", "Rydberg")
    ]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        raw = list(pool.map(_run_named_task, tasks))
    elapsed = time.perf_counter() - t0
    payload = {"n14": raw, "elapsed_s": elapsed}
    (out_dir / "part_n14.json").write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"[n={n_target} phase] Done 4 models in {elapsed:.1f}s", flush=True)
    return payload


def merge_and_export_csv(out_dir: Path) -> None:
    p1 = json.loads((out_dir / "part_exp1.json").read_text(encoding="utf-8"))
    p2 = json.loads((out_dir / "part_exp2345.json").read_text(encoding="utf-8"))
    p3 = json.loads((out_dir / "part_n14.json").read_text(encoding="utf-8"))

    merged = {
        "meta": {
            "exp1_elapsed_s": p1["elapsed_s"],
            "exp2345_elapsed_s": p2["elapsed_s"],
            "n14_elapsed_s": p3["elapsed_s"],
        },
        "exp1_models": p1["exp1_models"],
        "exp2_scaling_upto12": p2["exp2_scaling_upto12"],
        "exp2_scaling_all": p2["exp2_scaling_upto12"] + p3["n14"],
        "exp3_temp_sweep": p2["exp3_temp_sweep"],
        "exp3_alpha_sweep": p2["exp3_alpha_sweep"],
        "exp4_ablation": p2["exp4_ablation"],
        "exp5_random_500_records": p2["exp5_random_500_records"],
        "exp5_summary": p2["exp5_summary"],
    }
    merged_path = out_dir / "benchmark_results.json"
    merged_path.write_text(json.dumps(merged, indent=2), encoding="utf-8")

    csv_path = out_dir / "benchmark_summary.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow([
            "Section", "Regime", "Model", "N_inst",
            "Exact_0.5", "Exact_1.0", "Exact_2.0", "Exact_inf",
            "B_vol", "B_global", "B_basis", "B_naive", "B_S1", "Ours_0.5", "Ours_2.0", "Ours_inf",
            "Ratio_0.5_med", "Ratio_1.0_med", "Ratio_2.0_med", "Ratio_inf_med",
        ])
        for bkey, models_map in merged["exp1_models"].items():
            for model, agg in models_map.items():
                w.writerow([
                    "Exp1", bkey, model, agg["n_instances"],
                    f"{agg['exact']['0.5']['mean']:.4f}",
                    f"{agg['exact']['1.0']['mean']:.4f}",
                    f"{agg['exact']['2.0']['mean']:.4f}",
                    f"{agg['exact']['inf']['mean']:.4f}",
                    f"{agg['B_vol']['mean']:.4f}",
                    f"{agg['B_global']['mean']:.4f}",
                    f"{agg['B_basis']['mean']:.4f}",
                    f"{agg['B_naive_norm']['mean']:.4f}",
                    f"{agg['B_S1_svd_norm']['mean']:.4f}",
                    f"{agg['ours_best']['0.5']['mean']:.4f}",
                    f"{agg['ours_best']['2.0']['mean']:.4f}",
                    f"{agg['ours_best']['inf']['mean']:.4f}",
                    f"{agg['ratio']['0.5']['median']:.3f}",
                    f"{agg['ratio']['1.0']['median']:.3f}",
                    f"{agg['ratio']['2.0']['median']:.3f}",
                    f"{agg['ratio']['inf']['median']:.3f}",
                ])
        for topo, agg in merged["exp5_summary"].items():
            w.writerow([
                "Exp5", "rand_beta", topo, agg["n_instances"],
                f"{agg['exact']['0.5']['mean']:.4f}",
                f"{agg['exact']['1.0']['mean']:.4f}",
                f"{agg['exact']['2.0']['mean']:.4f}",
                f"{agg['exact']['inf']['mean']:.4f}",
                f"{agg['B_vol']['mean']:.4f}",
                f"{agg['B_global']['mean']:.4f}",
                f"{agg['B_basis']['mean']:.4f}",
                f"{agg['B_naive_norm']['mean']:.4f}",
                f"{agg['B_S1_svd_norm']['mean']:.4f}",
                f"{agg['ours_best']['0.5']['mean']:.4f}",
                f"{agg['ours_best']['2.0']['mean']:.4f}",
                f"{agg['ours_best']['inf']['mean']:.4f}",
                f"{agg['ratio']['0.5']['median']:.3f}",
                f"{agg['ratio']['1.0']['median']:.3f}",
                f"{agg['ratio']['2.0']['median']:.3f}",
                f"{agg['ratio']['inf']['median']:.3f}",
            ])
    print(f"Merged results saved to {merged_path} and {csv_path}.", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--phase", choices=("exp1", "exp2345", "n14", "merge", "dry_run"), default="dry_run")
    parser.add_argument("--workers", type=int, default=64)
    parser.add_argument("--out-dir", type=Path, default=Path("results"))
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)

    if args.phase == "exp1":
        run_exp1_phase(args.workers, args.out_dir, dry_run=False)
    elif args.phase == "exp2345":
        run_exp2345_phase(args.workers, args.out_dir, dry_run=False)
    elif args.phase == "n14":
        run_n14_phase(min(args.workers, 4), args.out_dir, dry_run=False)
    elif args.phase == "merge":
        merge_and_export_csv(args.out_dir)
    elif args.phase == "dry_run":
        run_exp1_phase(args.workers, args.out_dir, dry_run=True)
        run_exp2345_phase(args.workers, args.out_dir, dry_run=True)
        run_n14_phase(min(args.workers, 2), args.out_dir, dry_run=True)
        merge_and_export_csv(args.out_dir)


if __name__ == "__main__":
    main()
