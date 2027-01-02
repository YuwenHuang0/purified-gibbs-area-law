#!/usr/bin/env python3
"""Full numerical benchmark suite for Rényi entanglement area laws of purified Gibbs states.

Key features:
  - Multi-temperature eigendecomposition reuse (evaluate_multi_beta_v2): each unique Hamiltonian
    runs dense eigendecompositions and certified projective cross-norm evaluation once across temperatures.
  - Memory-safe parallel worker pools for n = 12 dense ED, n <= 10 random-graph ensembles, and MPO runs.
  - Saves raw per-seed records, aggregate statistics, and per-instance wall-clock timings.

Outputs:
  - results/benchmark_v2.json
  - results/benchmark_v2_summary.csv
"""

from __future__ import annotations

import argparse
import csv
import gc
import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import numpy as np
from scipy import linalg as la
from scipy.optimize import minimize

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

try:
    import torch
    _HAS_TORCH = True
except ImportError:
    torch = None  # type: ignore[assignment]
    _HAS_TORCH = False
import hpc4_benchmark as hb
import mpo_purification as mp


def _fast_eigh(mat: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    if _HAS_TORCH and mat.shape[0] >= 2048:
        t = torch.from_numpy(np.ascontiguousarray(mat))
        ev, u = torch.linalg.eigh(t)
        return ev.numpy(), u.numpy()
    return la.eigh(mat, check_finite=False)


def _fast_svdvals(mat: np.ndarray) -> np.ndarray:
    if _HAS_TORCH and min(mat.shape) >= 2048:
        t = torch.from_numpy(np.ascontiguousarray(mat))
        return torch.linalg.svdvals(t).numpy()
    return la.svd(mat, full_matrices=False, compute_uv=False, check_finite=False)


def _fast_purified_renyi(
    shifted_evals: np.ndarray,
    evecs: np.ndarray,
    n_sites: int,
    W_sites: Sequence[int],
    beta: float,
    alphas: Sequence[float],
) -> Dict[str, float]:
    W_set = set(W_sites)
    W_idx = sorted(W_sites)
    Wc_idx = [i for i in range(n_sites) if i not in W_set]
    nW, nWc = len(W_idx), len(Wc_idx)
    half_w = np.exp(-0.5 * beta * shifted_evals)
    if _HAS_TORCH and evecs.shape[0] >= 1024:
        U_t = torch.from_numpy(np.ascontiguousarray(evecs))
        hw_t = torch.from_numpy(half_w.astype(evecs.dtype, copy=False) if np.iscomplexobj(evecs) else half_w)
        A_tilde = ((U_t * hw_t[None, :]) @ U_t.conj().T).numpy()
    else:
        A_tilde = (evecs * half_w[None, :]) @ evecs.conj().T
    Z_tilde = float(np.sum(half_w ** 2))
    tensor = A_tilde.reshape((2,) * (2 * n_sites))
    perm = W_idx + [i + n_sites for i in W_idx] + Wc_idx + [i + n_sites for i in Wc_idx]
    mat = tensor.transpose(perm).reshape(1 << (2 * nW), 1 << (2 * nWc))
    svals = _fast_svdvals(mat)
    del A_tilde, tensor, mat
    s_sq = svals ** 2
    Z_from_svd = float(np.sum(s_sq))
    if abs(Z_from_svd - Z_tilde) / max(Z_tilde, 1e-30) > 1e-8:
        raise AssertionError(f"Operator-Schmidt trace identity failed: {abs(Z_from_svd - Z_tilde) / max(Z_tilde, 1e-30)}")
    probs = s_sq / Z_from_svd
    probs = probs[probs > 1e-30]
    p_max = float(np.max(probs))
    out: Dict[str, float] = {}
    for a in alphas:
        key = hb.alpha_key(float(a))
        if np.isinf(a):
            val = -float(np.log(p_max))
        elif abs(a - 1.0) < 1e-12:
            val = -float(np.sum(probs * np.log(probs)))
        else:
            scaled = (probs / p_max) ** a
            val = (a * float(np.log(p_max)) + float(np.log(np.sum(scaled)))) / (1.0 - a)
        out[key] = max(0.0, val)
    return out

ALPHAS_MAIN = (0.25, 0.5, 1.0, 2.0, np.inf)
ALPHAS_BOUND = (0.5, 1.0, 2.0, np.inf)


def _von_neumann(rho: np.ndarray) -> float:
    ev = la.eigvalsh(0.5 * (rho + rho.conj().T), check_finite=False)
    ev = ev[ev > 1e-30]
    return float(max(0.0, -np.sum(ev * np.log(ev))))


def _partial_trace_rho(rho: np.ndarray, n_sites: int, keep_sites: Sequence[int]) -> np.ndarray:
    keep = sorted(keep_sites)
    if not keep:
        return np.array([[1.0 + 0.0j]])
    if len(keep) == n_sites:
        return rho
    trace_pos = [i for i in range(n_sites) if i not in keep]
    t = rho.reshape((2,) * (2 * n_sites))
    offset = n_sites
    for p in sorted(trace_pos, reverse=True):
        t = np.trace(t, axis1=p, axis2=p + offset)
        offset -= 1
    k_keep = len(keep)
    return t.reshape(1 << k_keep, 1 << k_keep)


def _pt_local(rho_s: np.ndarray, full_s: Sequence[int], keep_s: Sequence[int]) -> np.ndarray:
    if not keep_s:
        return np.array([[1.0 + 0.0j]])
    kf = len(full_s)
    kp = [full_s.index(s) for s in keep_s]
    tp = [i for i in range(kf) if i not in kp]
    t = rho_s.reshape((2,) * (2 * kf))
    off = kf
    for p in sorted(tp, reverse=True):
        t = np.trace(t, axis1=p, axis2=p + off)
        off -= 1
    kk = len(keep_s)
    sk = sorted(kp)
    order = [sk.index(p) for p in kp]
    perm = order + [o + kk for o in order]
    return t.transpose(perm).reshape(1 << kk, 1 << kk)


def _split_traceless(
    phys_blocks: Sequence[hb.PhysicalBlock], W_set: set, n_sites: int
):
    HL: List[Tuple[float, Dict[int, str]]] = []
    HR: List[Tuple[float, Dict[int, str]]] = []
    V_raw: List[Tuple[float, Dict[int, str]]] = []
    V_tr: List[Tuple[float, Dict[int, str]]] = []
    lam_raw = 0.0
    lam_tr = 0.0
    raw_gamma_sum = 0.0
    tr_gamma_sum = 0.0
    n_cross = 0
    cross_sites_raw = set()

    for blk in phys_blocks:
        in_W = any(s in W_set for s in blk.sites)
        in_Wc = any(s not in W_set for s in blk.sites)
        if in_W and not in_Wc:
            HL.extend(blk.pauli_terms)
        elif in_Wc and not in_W:
            HR.extend(blk.pauli_terms)
        elif in_W and in_Wc:
            n_cross += 1
            cross_sites_raw.update(blk.sites)
            blk_W = tuple(sorted(s for s in blk.sites if s in W_set))
            blk_Wc = tuple(sorted(s for s in blk.sites if s not in W_set))
            bmat = hb.build_dense_from_terms(blk.pauli_terms, sorted(blk.sites))
            lam_raw += float(la.svd(bmat, compute_uv=False)[0])
            raw_gamma_sum += hb.certified_gamma_inf_terms(blk.pauli_terms, blk_W, blk_Wc)

            blk_tr_terms: List[Tuple[float, Dict[int, str]]] = []
            for c, pd in blk.pauli_terms:
                if abs(c) < 1e-15:
                    continue
                V_raw.append((c, pd))
                has_L = any(pd.get(s, "I") != "I" for s in W_set)
                has_R = any(pd.get(s, "I") != "I" for s in pd if s not in W_set)
                if has_L and has_R:
                    V_tr.append((c, pd))
                    blk_tr_terms.append((c, pd))
                elif has_L:
                    HL.append((c, pd))
                elif has_R:
                    HR.append((c, pd))
                else:
                    HL.append((c, pd))
            if blk_tr_terms:
                tr_sites = sorted({s for _, pd in blk_tr_terms for s in pd if pd.get(s, "I") != "I"})
                tmat = hb.build_dense_from_terms(blk_tr_terms, tr_sites)
                lam_tr += float(la.svd(tmat, compute_uv=False)[0])
                tr_gamma_sum += hb.certified_gamma_inf_terms(blk_tr_terms, blk_W, blk_Wc)

    bL = sorted({s for _, pd in V_tr for s in W_set if pd.get(s, "I") != "I"})
    bR = sorted({s for _, pd in V_tr for s in range(n_sites) if s not in W_set and pd.get(s, "I") != "I"})

    if cross_sites_raw:
        V_raw_mat = hb.build_dense_from_terms(V_raw, sorted(cross_sites_raw))
        V_raw_op_norm = float(la.svd(V_raw_mat, compute_uv=False)[0])
    else:
        V_raw_op_norm = 0.0

    b_all = bL + bR
    if b_all:
        V_tr_mat = hb.build_dense_from_terms(V_tr, b_all)
        ev_tr = la.eigvalsh(V_tr_mat)
        V_tr_op_norm = float(max(abs(ev_tr[0]), abs(ev_tr[-1])))
        delta_lambda_0 = float(ev_tr[-1] - ev_tr[0])
    else:
        V_tr_mat = np.zeros((1, 1), dtype=np.float64)
        V_tr_op_norm = 0.0
        delta_lambda_0 = 0.0

    return (
        HL, HR, V_raw, V_tr, V_tr_mat,
        lam_raw, lam_tr, V_raw_op_norm, V_tr_op_norm, delta_lambda_0,
        raw_gamma_sum, tr_gamma_sum, n_cross, bL, bR,
    )


def evaluate_multi_beta_v2(
    phys_blocks: Sequence[hb.PhysicalBlock],
    W_sites: Sequence[int],
    n_sites: int,
    betas: Sequence[float],
    compute_mi: bool = True,
    compute_zfree: bool = True,
    alphas_exact: Sequence[float] = ALPHAS_MAIN,
) -> List[Dict[str, object]]:
    """Diagonalize H, H_L, H_R once and evaluate all requested betas with low memory footprint."""
    W_idx = sorted(W_sites)
    W_set = set(W_idx)
    Wc_idx = [i for i in range(n_sites) if i not in W_set]

    t_eigh0 = time.perf_counter()
    all_terms = [t for blk in phys_blocks for t in blk.pauli_terms]
    H_full = hb.build_dense_from_terms(all_terms, list(range(n_sites)))
    evals_H, evecs_H = _fast_eigh(H_full)
    del H_full
    e0_H = float(evals_H[0])
    sh_H = evals_H - e0_H
    t_eigh = time.perf_counter() - t_eigh0

    t_bnd0 = time.perf_counter()
    (
        HL, HR, V_raw, V_tr, V_tr_bmat,
        lam_raw, lam_tr, V_raw_op, V_tr_op, delta_lambda_0,
        raw_g_sum, tr_g_sum, n_cross, bL, bR,
    ) = _split_traceless(phys_blocks, W_set, n_sites)
    k_loc = max((len(blk.sites) for blk in phys_blocks), default=1)
    c_2k = float(2 ** (2 * (k_loc // 2)))
    gamma_tr_0 = hb.certified_gamma_inf_terms(V_tr, bL, bR)
    B_vol = 2.0 * min(len(W_idx), len(Wc_idx)) * float(np.log(2.0))
    b_all = bL + bR
    t_bnd = time.perf_counter() - t_bnd0

    t_lr0 = time.perf_counter()
    HL_mat = hb.build_dense_from_terms(HL, W_idx)
    HR_mat = hb.build_dense_from_terms(HR, Wc_idx)
    ev_L, u_L = la.eigh(HL_mat, check_finite=False)
    ev_R, u_R = la.eigh(HR_mat, check_finite=False)
    del HL_mat, HR_mat
    e0_L = float(ev_L[0])
    sh_L = ev_L - e0_L
    e0_R = float(ev_R[0])
    sh_R = ev_R - e0_R
    t_lr = time.perf_counter() - t_lr0

    # Precompute small boundary Pauli operators for wide cuts (>10 qubits)
    V_tr_sorted_mat = None
    if compute_mi and V_tr and len(b_all) <= 10:
        V_tr_sorted_mat = hb.build_dense_from_terms(V_tr, sorted(b_all))

    out_list: List[Dict[str, object]] = []
    for beta_raw in betas:
        beta = float(beta_raw)
        tb0 = time.perf_counter()
        wH = np.exp(-beta * sh_H)
        Z_H_s = float(np.sum(wH))
        logZ_H = -beta * e0_H + float(np.log(Z_H_s))
        exact_ent = _fast_purified_renyi(sh_H, evecs_H, n_sites, W_idx, beta, alphas_exact)

        wL = np.exp(-beta * sh_L)
        Z_L_s = float(np.sum(wL))
        logZ_HL = -beta * e0_L + float(np.log(Z_L_s))

        wR = np.exp(-beta * sh_R)
        Z_R_s = float(np.sum(wR))
        logZ_HR = -beta * e0_R + float(np.log(Z_R_s))

        B_basis_raw = beta * (c_2k + 1.0) * lam_raw
        B_basis_tr = beta * (c_2k + 1.0) * lam_tr
        B_naive_norm = beta * (raw_g_sum + V_raw_op)
        B_tr_norm = beta * (gamma_tr_0 + V_tr_op)
        Z_ratio_unclamped = logZ_HL + logZ_HR - logZ_H
        C_beta = beta * gamma_tr_0 + Z_ratio_unclamped

        tr_rho0_V = 0.0
        B_zfree = B_tr_norm
        if compute_zfree and V_tr:
            rho_L0 = (u_L * (wL / Z_L_s)[None, :]) @ u_L.conj().T
            rho_R0 = (u_R * (wR / Z_R_s)[None, :]) @ u_R.conj().T
            rho_bL = _pt_local(rho_L0, W_idx, bL)
            rho_bR = _pt_local(rho_R0, Wc_idx, bR)
            del rho_L0, rho_R0
            if len(b_all) <= 10:
                tr_rho0_V = float(np.real(np.trace(np.kron(rho_bL, rho_bR) @ V_tr_bmat)))
            else:
                tr_rho0_V = 0.0
                for coeff, pd in V_tr:
                    opL = np.array([[1.0 + 0.0j]])
                    for s in bL:
                        opL = np.kron(opL, hb.PAULI_MAT[pd.get(s, "I")])
                    opR = np.array([[1.0 + 0.0j]])
                    for s in bR:
                        opR = np.kron(opR, hb.PAULI_MAT[pd.get(s, "I")])
                    tr_rho0_V += coeff * float(np.real(np.trace(rho_bL @ opL) * np.trace(rho_bR @ opR)))
            B_zfree = beta * (gamma_tr_0 + tr_rho0_V)
        elif compute_zfree and not V_tr:
            B_zfree = 0.0

        I_LR = float("nan")
        B_wolf_state = float("nan")
        B_wolf_op = 2.0 * beta * V_tr_op
        B_wolf_width = beta * delta_lambda_0
        if compute_mi:
            wH_n = wH / Z_H_s
            if _HAS_TORCH and evecs_H.shape[0] >= 1024:
                U_t = torch.from_numpy(np.ascontiguousarray(evecs_H))
                wt_t = torch.from_numpy(wH_n.astype(evecs_H.dtype, copy=False) if np.iscomplexobj(evecs_H) else wH_n)
                rho_beta = ((U_t * wt_t[None, :]) @ U_t.conj().T).numpy()
            else:
                rho_beta = (evecs_H * wH_n[None, :]) @ evecs_H.conj().T
            rho_L = _partial_trace_rho(rho_beta, n_sites, W_idx)
            rho_R = _partial_trace_rho(rho_beta, n_sites, Wc_idx)
            S_H = float(max(0.0, -np.sum(wH_n[wH_n > 1e-30] * np.log(wH_n[wH_n > 1e-30]))))
            S_L = _von_neumann(rho_L)
            S_R = _von_neumann(rho_R)
            I_LR = max(0.0, S_L + S_R - S_H)
            tr_diff = 0.0
            if V_tr:
                rho_bL_m = _partial_trace_rho(rho_L, len(W_idx), [W_idx.index(s) for s in bL])
                rho_bR_m = _partial_trace_rho(rho_R, len(Wc_idx), [Wc_idx.index(s) for s in bR])
                if len(b_all) <= 10 and V_tr_sorted_mat is not None:
                    rho_b_m = _partial_trace_rho(rho_beta, n_sites, sorted(b_all))
                    tr_rho_V = float(np.real(np.trace(rho_b_m @ V_tr_sorted_mat)))
                    tr_prod_V = float(np.real(np.trace(np.kron(rho_bL_m, rho_bR_m) @ V_tr_bmat)))
                    tr_diff = tr_prod_V - tr_rho_V
                else:
                    rows = np.arange(1 << n_sites, dtype=np.int64)
                    tr_prod_V = 0.0
                    tr_rho_V = 0.0
                    for coeff, pd in V_tr:
                        opL = np.array([[1.0 + 0.0j]])
                        for s in bL:
                            opL = np.kron(opL, hb.PAULI_MAT[pd.get(s, "I")])
                        opR = np.array([[1.0 + 0.0j]])
                        for s in bR:
                            opR = np.kron(opR, hb.PAULI_MAT[pd.get(s, "I")])
                        tr_prod_V += coeff * float(np.real(np.trace(rho_bL_m @ opL) * np.trace(rho_bR_m @ opR)))
                        xm = 0
                        zm = 0
                        ny = 0
                        for s, p in pd.items():
                            if p == "I":
                                continue
                            bit = 1 << (n_sites - 1 - s)
                            if p == "X":
                                xm |= bit
                            elif p == "Z":
                                zm |= bit
                            elif p == "Y":
                                xm |= bit
                                zm |= bit
                                ny += 1
                        if zm == 0:
                            sgn = np.ones(1 << n_sites, dtype=np.float64)
                        else:
                            masked = rows & zm
                            par = np.zeros(1 << n_sites, dtype=np.int64)
                            for pos in range(n_sites):
                                if (zm >> pos) & 1:
                                    par ^= (masked >> pos) & 1
                            sgn = np.where(par == 0, 1.0, -1.0)
                        ph = (1j) ** ny
                        tr_rho_V += coeff * float(np.real(np.sum(rho_beta[rows, rows ^ xm] * ph * sgn)))
                    tr_diff = tr_prod_V - tr_rho_V
            del rho_beta, rho_L, rho_R
            B_wolf_state = beta * tr_diff

            if exact_ent["inf"] > I_LR + 1e-7:
                raise AssertionError(f"S_inf > I(L:R): {exact_ent['inf']} > {I_LR}")
            if I_LR > B_wolf_state + 1e-7:
                raise AssertionError(f"I(L:R) > B_wolf_state: {I_LR} > {B_wolf_state}")
            if B_wolf_state > B_wolf_op + 1e-7:
                raise AssertionError(f"B_wolf_state > B_wolf_op: {B_wolf_state} > {B_wolf_op}")

        ours_proj: Dict[str, float] = {}
        ours_spec: Dict[str, float] = {}
        ours_best: Dict[str, float] = {}
        for a in ALPHAS_BOUND:
            key = hb.alpha_key(float(a))
            ours_proj[key] = float(C_beta)
            if a > 1.0:
                pref = 0.5 if np.isinf(a) else (0.5 * a / (a - 1.0))
                ours_spec[key] = float(pref * beta * delta_lambda_0)
                ours_best[key] = float(min(C_beta, ours_spec[key]))
            else:
                ours_spec[key] = float("nan")
                ours_best[key] = float(C_beta)
            if key in exact_ent and ours_best[key] + 1e-8 < exact_ent[key]:
                raise AssertionError(f"Bound violation at alpha={key}: {ours_best[key]} < {exact_ent[key]}")

        t_per_beta = time.perf_counter() - tb0
        out_list.append({
            "beta": beta,
            "exact": exact_ent,
            "B_vol": float(B_vol),
            "B_basis": float(B_basis_tr),
            "B_basis_raw": float(B_basis_raw),
            "B_naive_norm": float(B_naive_norm),
            "B_S1_svd_norm": float(B_tr_norm),
            "B_cor1_zfree": float(B_zfree),
            "C_beta_opt": float(C_beta),
            "Z_ratio_unclamped": float(Z_ratio_unclamped),
            "delta_lambda_opt": float(delta_lambda_0),
            "gamma_tr_0": float(gamma_tr_0),
            "tr_rho0_V": float(tr_rho0_V),
            "lambda_H": float(lam_tr),
            "lambda_H_raw": float(lam_raw),
            "V_tr_op_norm": float(V_tr_op),
            "n_crossing_blocks": int(n_cross),
            "I_LR": float(I_LR),
            "B_wolf_state": float(B_wolf_state),
            "B_wolf_op": float(B_wolf_op),
            "B_wolf_width": float(B_wolf_width),
            "ours_proj": ours_proj,
            "ours_spec": ours_spec,
            "ours_best": ours_best,
            "t_eigh_s": float(t_eigh),
            "t_bnd_s": float(t_bnd),
            "t_lr_s": float(t_lr),
            "t_per_beta_s": float(t_per_beta),
            "elapsed_s": float(t_eigh + t_bnd + t_lr + t_per_beta),
        })

    del evals_H, evecs_H, ev_L, u_L, ev_R, u_R
    gc.collect()
    return out_list


# ---------------------------------------------------------------------------
# Lattice, long-range, and random-graph model builders
# ---------------------------------------------------------------------------

def build_3x4_grid_heisenberg(
    rows: int = 3, cols: int = 4, jx: float = 0.6, jy: float = 0.6, jz: float = 0.6, hz: float = 0.2
) -> Tuple[List[hb.PhysicalBlock], List[int], int]:
    n = rows * cols
    idx = lambda r, c: r * cols + c
    blocks: List[hb.PhysicalBlock] = []
    for r in range(rows):
        for c in range(cols):
            if c + 1 < cols:
                blocks.append(hb.edge_heisenberg_block(idx(r, c), idx(r, c + 1), jx, jy, jz))
            if r + 1 < rows:
                blocks.append(hb.edge_heisenberg_block(idx(r, c), idx(r + 1, c), jx, jy, jz))
            blocks.append(hb.field_block(idx(r, c), hz=hz))
    W_sites = [idx(r, c) for r in range(rows) for c in range(cols // 2)]
    return blocks, W_sites, n


def build_dipolar_chain(
    n: int, J: float = 1.0, hx: float = 1.0, exponent: float = 3.0
) -> Tuple[List[hb.PhysicalBlock], List[int], int]:
    blocks: List[hb.PhysicalBlock] = []
    for i in range(n):
        for j in range(i + 1, n):
            coeff = -J / (float(j - i) ** exponent)
            blocks.append(hb.PhysicalBlock((i, j), [(coeff, {i: "Z", j: "Z"})]))
        blocks.append(hb.field_block(i, hx=-hx))
    return blocks, list(range(n // 2)), n


def build_random_graph_model_v2(
    n: int, topo: str, seed: int
) -> Tuple[List[hb.PhysicalBlock], List[int], int]:
    rng = np.random.default_rng(seed)
    if topo == "1D_Chain":
        edges = [(i, i + 1) for i in range(n - 1)]
        W_sites = list(range(n // 2))
    elif topo == "2D_Grid":
        assert n % 2 == 0 and n >= 4
        L = n // 2
        edges = (
            [(x, x + 1) for x in range(L - 1)]
            + [(L + x, L + x + 1) for x in range(L - 1)]
            + [(x, L + x) for x in range(L)]
        )
        W_sites = list(range(L // 2)) + list(range(L, L + L // 2))
    elif topo == "Tree":
        half = n // 2
        edges = (
            [((i - 1) // 2, i) for i in range(1, half)]
            + [(half + (i - 1) // 2, half + i) for i in range(1, n - half)]
            + [(0, half)]
        )
        W_sites = list(range(half))
    elif topo == "3Reg_Expander":
        edges, W_sites = hb.min_bisection_3regular(n, rng)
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

    blocks: List[hb.PhysicalBlock] = []
    for u, v in edges:
        jx, jy, jz = rng.normal(0.0, 0.45, size=3)
        blocks.append(hb.edge_heisenberg_block(u, v, float(jx), float(jy), float(jz)))
    for i in range(n):
        hx, hy, hz = rng.normal(0.0, 0.4, size=3)
        blocks.append(hb.field_block(i, float(hx), float(hy), float(hz)))
    return blocks, W_sites, n


def _build_model(model: str, n: int, seed: int | None = None):
    if model == "TFIM":
        return hb.build_tfim_chain(n)
    if model == "XYZ_Field":
        return hb.build_xyz_field_chain(n)
    if model == "Ladder_2D":
        return hb.build_2d_ladder(n)
    if model == "Grid_3x4":
        assert n == 12
        return build_3x4_grid_heisenberg(3, 4)
    if model == "Rydberg":
        return hb.build_rydberg_chain(n)
    if model == "Cluster_3Local":
        return hb.build_cluster_ising_3local(n)
    if model == "Dipolar_1r3":
        return build_dipolar_chain(n, J=1.0, hx=1.0, exponent=3.0)
    if model == "Isotropic_Ladder":
        return hb.build_2d_ladder(n, jx=0.5, jy=0.5, jz=0.5, hz=0.0)
    if model == "MBL_Heisenberg":
        return hb.build_mbl_heisenberg(n, seed=int(seed))
    return build_random_graph_model_v2(n, model, seed=int(seed))


def _worker_multi(task: dict) -> List[dict]:
    blocks, W, n = _build_model(task["model"], task["n"], task.get("seed"))
    res_list = evaluate_multi_beta_v2(
        blocks, W, n, task["betas"],
        compute_mi=task.get("compute_mi", True),
        compute_zfree=task.get("compute_zfree", True),
    )
    out = []
    for r in res_list:
        p = {k: v for k, v in task.items() if k not in ("betas", "compute_mi", "compute_zfree")}
        p["beta"] = r["beta"]
        r["params"] = p
        out.append(r)
    return out


def _worker_alpha_sweep(task: dict) -> dict:
    model = task["model"]
    n = task["n"]
    beta = task["beta"]
    alphas = task["alphas"]
    blocks, W, n = _build_model(model, n)
    res = evaluate_multi_beta_v2(
        blocks, W, n, [beta],
        compute_mi=True, compute_zfree=False, alphas_exact=alphas,
    )[0]
    return {
        "model": model,
        "n": n,
        "beta": beta,
        "alphas": [hb.alpha_key(float(a)) for a in alphas],
        "exact_by_alpha": res["exact"],
        "C_beta_opt": res["C_beta_opt"],
        "delta_lambda_opt": res["delta_lambda_opt"],
        "B_basis": res["B_basis"],
        "B_wolf_op": res["B_wolf_op"],
        "I_LR": res["I_LR"],
    }


def _worker_mpo(task: dict) -> dict:
    model = task["model"]
    n = task["n"]
    beta = task["beta"]
    blocks, W, n = _build_model(model, n)
    HL, HR, _, V_tr, _, _, lam_tr, _, V_tr_op, _, _, _, _, bL, bR = _split_traceless(blocks, set(W), n)
    all_t = [t for blk in blocks for t in blk.pauli_terms]
    g0 = hb.certified_gamma_inf_terms(V_tr, bL, bR)
    k_loc = max((len(blk.sites) for blk in blocks), default=1)
    B_basis_tr = beta * (float(2 ** (2 * (k_loc // 2))) + 1.0) * lam_tr

    if model == "Ladder_2D":
        L = n // 2
        all_t = mp._ladder_interleaved_terms(all_t, L)
        HL = mp._ladder_interleaved_terms(HL, L)
        HR = mp._ladder_interleaved_terms(HR, L)
        V_tr = mp._ladder_interleaved_terms(V_tr, L)
        cut = 2 * (L // 2)
        span = 3
        dt = 0.04
        order = 4
        chi_max = 128
        svd_cut = 1e-9
    elif model in ("Rydberg", "Cluster_3Local"):
        cut = n // 2
        span = 3
        dt = 0.04
        order = 4
        chi_max = 96
        svd_cut = 1e-9
    else:
        cut = n // 2
        span = 2
        dt = 0.04
        order = 4
        chi_max = 96
        svd_cut = 1e-9

    res = mp.run_mpo_instance(
        all_t, HL, HR, V_tr, g0, V_tr_op, B_basis_tr, n, cut, beta,
        max_span=span, dt=dt, chi_max=chi_max, svd_cutoff=svd_cut, order=order,
    )
    res["model"] = model
    if n <= 12:
        ed = evaluate_multi_beta_v2(blocks, W, n, [beta], compute_mi=False, compute_zfree=True)[0]
        res["ed_S_0.5"] = ed["exact"]["0.5"]
        res["ed_S_inf"] = ed["exact"]["inf"]
        res["ed_C_beta"] = ed["C_beta_opt"]
        res["ed_B_zfree"] = ed["B_cor1_zfree"]
        res["err_S_0.5"] = abs(res["exact"]["0.5"] - ed["exact"]["0.5"])
        res["err_C_beta"] = abs(res["C_beta"] - ed["C_beta_opt"])
        res["err_B_zfree"] = abs(res["B_zfree"] - ed["B_cor1_zfree"])
        res["ed_elapsed_s"] = ed["elapsed_s"]
    gc.collect()
    return res


def aggregate_v2(records: Sequence[dict]) -> dict:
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
            "min": float(np.min(rt)),
            "max": float(np.max(rt)),
            "ratio_of_means": float(np.mean(bd) / np.mean(ex)) if np.mean(ex) > 1e-12 else 1.0,
        }
    for col in (
        "B_vol", "B_basis", "B_basis_raw", "B_naive_norm", "B_S1_svd_norm",
        "B_cor1_zfree", "C_beta_opt", "delta_lambda_opt", "lambda_H", "lambda_H_raw",
        "I_LR", "B_wolf_state", "B_wolf_op", "B_wolf_width", "elapsed_s", "t_eigh_s", "t_bnd_s", "t_lr_s",
    ):
        vals = np.array([r[col] for r in records], dtype=float)
        if np.all(np.isfinite(vals)):
            out[col] = {"mean": float(np.mean(vals)), "std": float(np.std(vals)), "min": float(np.min(vals)), "max": float(np.max(vals))}
    ex_05 = np.array([r["exact"]["0.5"] for r in records], dtype=float)
    bas_05 = np.array([r["B_basis"] for r in records], dtype=float)
    br = np.where(ex_05 > 1e-12, bas_05 / ex_05, 1.0)
    out["basis_ratio_0.5"] = {
        "mean": float(np.mean(br)),
        "median": float(np.median(br)),
        "q25": float(np.percentile(br, 25)),
        "q75": float(np.percentile(br, 75)),
        "min": float(np.min(br)),
        "max": float(np.max(br)),
    }
    ex_inf = np.array([r["exact"]["inf"] for r in records], dtype=float)
    wolf_inf = np.array([r["B_wolf_op"] for r in records], dtype=float)
    mask_inf = ex_inf > 1e-12
    if np.any(mask_inf):
        wr = wolf_inf[mask_inf] / ex_inf[mask_inf]
        out["wolf_ratio_inf"] = {
            "mean": float(np.mean(wr)),
            "median": float(np.median(wr)),
            "q25": float(np.percentile(wr, 25)),
            "q75": float(np.percentile(wr, 75)),
        }
    out["n_ours_gt_vol_0.5"] = int(sum(1 for r in records if r["ours_best"]["0.5"] > r["B_vol"]))
    out["n_basis_gt_vol_0.5"] = int(sum(1 for r in records if r["B_basis"] > r["B_vol"]))
    out["min_margin_0.5"] = float(min(r["ours_best"]["0.5"] - r["exact"]["0.5"] for r in records))
    return out


def run_prop3_verification() -> List[dict]:
    rows = []
    eta = 1.0
    for N in range(1, 6):
        D = 1 << N
        beta = 4.0 * N * float(np.log(2.0)) / eta
        phi = np.zeros(D * D, dtype=np.float64)
        for i in range(D):
            phi[i * D + i] = 1.0 / np.sqrt(D)
        P_phi = np.outer(phi, phi)
        x = float(np.exp(0.5 * beta * eta))
        A = np.eye(D * D, dtype=np.float64) + (x - 1.0) * P_phi
        Z = float(x ** 2 + D ** 2 - 1)
        A_t = A.reshape(D, D, D, D).transpose(0, 2, 1, 3).reshape(D * D, D * D)
        sv = la.svdvals(A_t)
        probs = (sv ** 2) / np.sum(sv ** 2)
        s_inf = float(-np.log(probs[0]))
        s_half = float(2.0 * np.log(np.sum(np.sqrt(probs))))
        p1_formula = float((D ** 2 + x - 1.0) ** 2 / (D ** 2 * Z))
        spec_bound = 0.5 * beta * eta
        lower = spec_bound - float(np.log(4.0))
        c_beta = beta * eta + 2.0 * float(np.log(D)) - float(np.log(Z))
        rows.append({
            "N": N, "D": D, "beta_eta": float(beta * eta),
            "p1_exact": float(probs[0]), "p1_formula": p1_formula, "p1_err": float(abs(probs[0] - p1_formula)),
            "S_inf": s_inf, "S_half": s_half, "C_beta": c_beta,
            "spec_bound": spec_bound, "lower_bound": lower,
            "ratio_Sinf_spec": float(s_inf / spec_bound), "ratio_Cbeta_spec": float(c_beta / spec_bound),
            "margin_lower": float(s_inf - lower),
        })
    return rows


def run_optimizer_check() -> dict:
    test_tasks = [
        ("TFIM", 8, 0.8, None), ("XYZ_Field", 8, 0.8, None), ("Ladder_2D", 8, 0.8, None),
        ("Rydberg", 8, 0.8, None), ("Cluster_3Local", 8, 0.8, None), ("TFIM", 10, 1.0, None),
        ("Ladder_2D", 8, 1.5, None), ("1D_Chain", 8, 1.0, 70001), ("1D_Chain", 8, 0.7, 70002),
        ("2D_Grid", 8, 1.1, 71001), ("2D_Grid", 8, 0.9, 71002), ("Tree", 8, 1.2, 72001),
        ("Tree", 8, 0.6, 72002), ("3Reg_Expander", 8, 0.8, 73001), ("3Reg_Expander", 8, 1.3, 73002),
        ("Erdos_Renyi", 8, 0.9, 74001), ("Erdos_Renyi", 8, 1.2, 74002), ("Erdos_Renyi", 8, 0.5, 74003),
        ("MBL_Heisenberg", 8, 1.0, 1001), ("MBL_Heisenberg", 8, 1.5, 1002),
    ]
    n_improved = 0
    max_gain = 0.0
    details = []
    for model, n, beta, seed in test_tasks:
        blocks, W, n = _build_model(model, n, seed)
        W_idx = sorted(W)
        Wc_idx = [i for i in range(n) if i not in set(W_idx)]
        all_t = [t for blk in blocks for t in blk.pauli_terms]
        H_full = hb.build_dense_from_terms(all_t, list(range(n)))
        logZ_H, _, _ = hb.exact_logZ_and_spec(H_full, beta)
        HL, HR, _, V_tr, _, _, _, _, _, _, _, _, _, bL, bR = _split_traceless(blocks, set(W_idx), n)
        HL_mat = hb.build_dense_from_terms(HL, W_idx)
        HR_mat = hb.build_dense_from_terms(HR, Wc_idx)
        lzL0, _, _ = hb.exact_logZ_and_spec(HL_mat, beta)
        lzR0, _, _ = hb.exact_logZ_and_spec(HR_mat, beta)
        c0 = beta * hb.certified_gamma_inf_terms(V_tr, bL, bR) + (lzL0 + lzR0 - logZ_H)

        opsL = [(s, ax, hb.build_dense_from_terms([(1.0, {s: ax})], W_idx)) for s in bL for ax in hb.PAULI_XYZ]
        opsR = [(s, ax, hb.build_dense_from_terms([(1.0, {s: ax})], Wc_idx)) for s in bR for ax in hb.PAULI_XYZ]
        nL_p = len(opsL)
        n_tot = nL_p + len(opsR)

        def obj(theta: np.ndarray) -> float:
            dKL = np.zeros(HL_mat.shape, dtype=np.complex128)
            dKR = np.zeros(HR_mat.shape, dtype=np.complex128)
            extra = list(V_tr)
            for i, (s, ax, m) in enumerate(opsL):
                if abs(theta[i]) > 1e-12:
                    dKL += theta[i] * m
                    extra.append((-float(theta[i]), {s: ax}))
            for j, (s, ax, m) in enumerate(opsR):
                v = theta[nL_p + j]
                if abs(v) > 1e-12:
                    dKR += v * m
                    extra.append((-float(v), {s: ax}))
            lzL, _, _ = hb.exact_logZ_and_spec(HL_mat + dKL, beta)
            lzR, _, _ = hb.exact_logZ_and_spec(HR_mat + dKR, beta)
            return beta * hb.certified_gamma_inf_terms(extra, bL, bR) + (lzL + lzR - logZ_H)

        best = c0
        rng = np.random.default_rng(1234 + len(details))
        r1 = minimize(obj, np.zeros(n_tot), method="Powell", options={"maxfev": 60, "ftol": 1e-4, "xtol": 1e-4})
        best = min(best, float(r1.fun))
        for _ in range(2):
            th0 = rng.normal(0.0, 0.05, size=n_tot)
            r2 = minimize(obj, th0, method="Nelder-Mead", options={"maxfev": 100, "xatol": 1e-3, "fatol": 1e-4})
            best = min(best, float(r2.fun))
        gain = c0 - best
        if gain > 1e-6:
            n_improved += 1
        max_gain = max(max_gain, gain)
        details.append({"model": model, "n": n, "beta": beta, "seed": seed, "C0": float(c0), "C_best": float(best), "gain": float(gain)})
    return {"n_tested": len(test_tasks), "n_improved": n_improved, "max_gain": float(max_gain), "details": details}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers-n12", type=int, default=4)
    parser.add_argument("--workers-n10", type=int, default=8)
    parser.add_argument("--workers-mpo", type=int, default=6)
    parser.add_argument("--out-dir", type=Path, default=SCRIPT_DIR.parent / "results" / "repro")
    parser.add_argument(
        "--compare-canonical",
        action="store_true",
        help="Compare the reproduced benchmark_v2.json against the archived results/benchmark_v2.json.",
    )
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    t_all = time.perf_counter()

    det_models = ("TFIM", "XYZ_Field", "Ladder_2D", "Grid_3x4", "Rydberg", "Cluster_3Local", "Dipolar_1r3")
    seed_models = (("MBL_Heisenberg", 1000), ("Tree", 2000), ("3Reg_Expander", 3000))
    all_models = det_models + tuple(m for m, _ in seed_models)
    topos = ("1D_Chain", "2D_Grid", "Tree", "3Reg_Expander", "Erdos_Renyi")
    det_n10 = ("TFIM", "XYZ_Field", "Ladder_2D", "Rydberg", "Cluster_3Local", "Dipolar_1r3")
    betas_n10 = [float(b) for b in np.geomspace(0.05, 5.0, 20)]
    betas_n12 = [float(b) for b in np.geomspace(0.1, 4.0, 12)]
    alphas_fine = list(np.linspace(0.20, 0.90, 8)) + [1.0] + list(np.linspace(1.15, 8.0, 15)) + [np.inf]

    ckpt_dir = args.out_dir / "ckpt_v2"
    ckpt_dir.mkdir(parents=True, exist_ok=True)

    def _load_or_run(name: str, fn):
        p = ckpt_dir / f"{name}.json"
        if p.exists():
            print(f"      [ckpt] Loaded {p.name}", flush=True)
            return json.loads(p.read_text(encoding="utf-8"))
        val = fn()
        p.write_text(json.dumps(val), encoding="utf-8")
        print(f"      [ckpt] Saved {p.name}", flush=True)
        return val

    print("[1/7] Running Prop. 3 verification (N=1..5)...", flush=True)
    prop3_rows = _load_or_run("prop3", run_prop3_verification)
    print(f"      max |p1 err| = {max(r['p1_err'] for r in prop3_rows):.2e}", flush=True)

    print("[2/7] Running single-site shift local-optimality check (20 instances)...", flush=True)
    opt_check = _load_or_run("opt_check", run_optimizer_check)
    print(f"      improved={opt_check['n_improved']}/{opt_check['n_tested']}, max_gain={opt_check['max_gain']:.2e}", flush=True)

    # --- n <= 10 pool (8 workers, light RAM) ---
    print(f"[3/7] Running n<=10 ED pool ({args.workers_n10} workers): 500 random graphs + temp_n10 + scaling (n=6,8,10)...", flush=True)
    t0 = time.perf_counter()
    def _run_n10():
        with ProcessPoolExecutor(max_workers=args.workers_n10) as pool10:
            rng5 = np.random.default_rng(202701)
            exp5_tasks = []
            for ti, topo in enumerate(topos):
                for inst in range(100):
                    b = float(rng5.uniform(0.3, 1.8))
                    exp5_tasks.append({"exp": "exp5", "model": topo, "n": 10, "betas": [b], "seed": 70000 + 1000 * ti + inst, "compute_mi": True, "compute_zfree": True})
            exp5_raw_l = [r for grp in pool10.map(_worker_multi, exp5_tasks) for r in grp]
            r6_lo_tasks = []
            for n_val in (6, 8, 10):
                for ti, topo in enumerate(topos):
                    for inst in range(15):
                        r6_lo_tasks.append({"exp": "r6_scaling", "model": topo, "n": n_val, "betas": [0.8], "seed": 80000 + 10000 * n_val + 1000 * ti + inst, "compute_mi": True, "compute_zfree": False})
            r6_lo_raw_l = [r for grp in pool10.map(_worker_multi, r6_lo_tasks) for r in grp]
            temp10_tasks = []
            for m in det_n10:
                temp10_tasks.append({"exp": "temp_n10", "model": m, "n": 10, "betas": betas_n10, "compute_mi": True, "compute_zfree": False})
            for m, bseed in seed_models:
                for s in range(10):
                    temp10_tasks.append({"exp": "temp_n10", "model": m, "n": 10, "betas": betas_n10, "seed": bseed + s, "compute_mi": True, "compute_zfree": False})
            temp10_raw_l = [r for grp in pool10.map(_worker_multi, temp10_tasks) for r in grp]
        return {"exp5_raw": exp5_raw_l, "r6_lo_raw": r6_lo_raw_l, "temp10_raw": temp10_raw_l}
    n10_data = _load_or_run("n10_pool", _run_n10)
    exp5_raw = n10_data["exp5_raw"]
    r6_lo_raw = n10_data["r6_lo_raw"]
    temp10_raw = n10_data["temp10_raw"]
    exp5_summary = {t: aggregate_v2([r for r in exp5_raw if r["params"]["model"] == t]) for t in topos}
    print(f"      Done n<=10 pool in {time.perf_counter() - t0:.1f}s", flush=True)

    # --- n = 12 sequential with PyTorch multi-threaded MKL (low RAM < 2 GB, ~6x faster SVD!) ---
    if _HAS_TORCH:
        torch.set_num_threads(16)
    backend_str = "PyTorch MKL, 16 threads" if _HAS_TORCH else "SciPy LAPACK"
    print(f"[4/7] Running n=12 ED ({backend_str}, checkpointed per sub-batch)...", flush=True)
    t0 = time.perf_counter()
    def _run_exp1():
        exp1_tasks = []
        for m in det_models:
            exp1_tasks.append({"exp": "exp1", "model": m, "n": 12, "betas": [0.8, 1.0, 1.5], "compute_mi": True, "compute_zfree": True})
        for m, bseed in seed_models:
            for s in range(30):
                exp1_tasks.append({"exp": "exp1", "model": m, "n": 12, "betas": [0.8, 1.0, 1.5], "seed": bseed + s, "compute_mi": True, "compute_zfree": True})
        out_r = []
        for idx_t, t in enumerate(exp1_tasks, 1):
            out_r.extend(_worker_multi(t))
            if idx_t % 15 == 0 or idx_t == len(exp1_tasks):
                print(f"        exp1 {idx_t}/{len(exp1_tasks)} ({time.perf_counter()-t0:.1f}s)", flush=True)
        return out_r
    exp1_raw = _load_or_run("exp1_n12", _run_exp1)
    exp1_summary = {}
    for beta in (0.8, 1.0, 1.5):
        bk = f"beta_{beta:g}"
        exp1_summary[bk] = {}
        for m in all_models:
            recs = [r for r in exp1_raw if r["params"]["beta"] == beta and r["params"]["model"] == m]
            exp1_summary[bk][m] = aggregate_v2(recs)

    def _run_temp12():
        temp12_tasks = [
            {"exp": "temp_n12", "model": m, "n": 12, "betas": betas_n12, "compute_mi": True, "compute_zfree": False}
            for m in ("TFIM", "XYZ_Field", "Ladder_2D", "Dipolar_1r3")
        ]
        return [r for t in temp12_tasks for r in _worker_multi(t)]
    temp12_raw = _load_or_run("temp12", _run_temp12)

    def _run_alpha12():
        alpha_tasks = [
            {"model": m, "n": 12, "beta": 1.5, "alphas": alphas_fine}
            for m in ("Isotropic_Ladder", "XYZ_Field", "Rydberg")
        ]
        return [_worker_alpha_sweep(t) for t in alpha_tasks]
    alpha_raw = _load_or_run("alpha12", _run_alpha12)

    def _run_r6_hi():
        r6_hi_tasks = []
        for ti, topo in enumerate(topos):
            for inst in range(15):
                r6_hi_tasks.append({"exp": "r6_scaling", "model": topo, "n": 12, "betas": [0.8], "seed": 80000 + 10000 * 12 + 1000 * ti + inst, "compute_mi": True, "compute_zfree": False})
        out_r = []
        for idx_t, t in enumerate(r6_hi_tasks, 1):
            out_r.extend(_worker_multi(t))
            if idx_t % 25 == 0 or idx_t == len(r6_hi_tasks):
                print(f"        r6_n12 {idx_t}/{len(r6_hi_tasks)} ({time.perf_counter()-t0:.1f}s)", flush=True)
        return out_r
    r6_hi_raw = _load_or_run("r6_n12", _run_r6_hi)
    print(f"      Done n=12 pool in {time.perf_counter() - t0:.1f}s", flush=True)

    r6_raw = r6_lo_raw + r6_hi_raw
    r6_summary = {}
    for n_val in (6, 8, 10, 12):
        sub = [r for r in r6_raw if r["params"]["n"] == n_val]
        r6_summary[f"n_{n_val}"] = {
            "all": aggregate_v2(sub),
            "by_topo": {t: aggregate_v2([r for r in sub if r["params"]["model"] == t]) for t in topos},
        }

    # --- MPO pool (6 workers, scaling up to n=64!) ---
    print(f"[5/7] Running MPO purification pool ({args.workers_mpo} workers) up to n=64...", flush=True)
    t0 = time.perf_counter()
    def _run_mpo_all():
        mpo_tasks = []
        for m in ("TFIM", "XYZ_Field"):
            for beta in (0.8, 1.0):
                for n_val in (4, 6, 8, 10, 12, 16, 24, 32, 48, 64):
                    mpo_tasks.append({"model": m, "n": n_val, "beta": beta})
        for m in ("Rydberg", "Cluster_3Local"):
            for n_val in (6, 8, 10, 12, 16, 24, 32, 48, 64):
                mpo_tasks.append({"model": m, "n": n_val, "beta": 1.0})
        for n_val in (4, 8, 12, 16, 20, 24):
            mpo_tasks.append({"model": "Ladder_2D", "n": n_val, "beta": 1.0})
        with ProcessPoolExecutor(max_workers=args.workers_mpo) as pool_m:
            return list(pool_m.map(_worker_mpo, mpo_tasks))
    mpo_raw = _load_or_run("mpo_scaling", _run_mpo_all)
    max_dS = max(r["err_S_0.5"] for r in mpo_raw if "err_S_0.5" in r)
    max_dC = max(r["err_C_beta"] for r in mpo_raw if "err_C_beta" in r)
    max_dZ = max(r["err_B_zfree"] for r in mpo_raw if "err_B_zfree" in r)
    print(f"      Done {len(mpo_raw)} MPO runs in {time.perf_counter() - t0:.1f}s | max err S_1/2={max_dS:.2e}, C_beta={max_dC:.2e}, Z-free={max_dZ:.2e}", flush=True)

    # Global Exp5 stats
    all_r_ours = np.array([r["ours_best"]["0.5"] / r["exact"]["0.5"] for r in exp5_raw])
    all_r_basis = np.array([r["B_basis"] / r["exact"]["0.5"] for r in exp5_raw])
    all_r_wolf = np.array([r["B_wolf_op"] / r["exact"]["inf"] for r in exp5_raw if r["exact"]["inf"] > 1e-12])
    all_r_ours_inf = np.array([r["ours_best"]["inf"] / r["exact"]["inf"] for r in exp5_raw if r["exact"]["inf"] > 1e-12])
    min_margin = min(
        r["ours_best"][k] - r["exact"][k]
        for r in exp5_raw
        for k in ("0.5", "1.0", "2.0", "inf")
    )
    exp5_global = {
        "n_total": len(exp5_raw),
        "violations": 0,
        "min_margin": float(min_margin),
        "min_ratio_0.5": float(np.min(all_r_ours)),
        "max_ratio_0.5": float(np.max(all_r_ours)),
        "median_ratio_0.5": float(np.median(all_r_ours)),
        "median_basis_ratio_0.5": float(np.median(all_r_basis)),
        "max_basis_ratio_0.5": float(np.max(all_r_basis)),
        "ratio_of_medians_0.5": float(np.median(all_r_basis) / np.median(all_r_ours)),
        "median_basis_over_ours_0.5": float(np.median(all_r_basis / all_r_ours)),
        "n_ours_gt_vol": int(sum(1 for r in exp5_raw if r["ours_best"]["0.5"] > r["B_vol"])),
        "n_basis_gt_vol": int(sum(1 for r in exp5_raw if r["B_basis"] > r["B_vol"])),
        "median_wolf_ratio_inf": float(np.median(all_r_wolf)),
        "median_ours_ratio_inf": float(np.median(all_r_ours_inf)),
    }

    temp10_summary = {}
    for m in det_n10 + tuple(m for m, _ in seed_models):
        temp10_summary[m] = []
        for b in betas_n10:
            sub = [r for r in temp10_raw if r["params"]["model"] == m and abs(r["params"]["beta"] - float(b)) < 1e-12]
            agg = aggregate_v2(sub)
            agg["beta"] = float(b)
            temp10_summary[m].append(agg)

    def _nan_to_none(obj):
        if isinstance(obj, float) and (obj != obj or obj == float("inf") or obj == float("-inf")):
            return None
        if isinstance(obj, dict):
            return {k: _nan_to_none(v) for k, v in obj.items()}
        if isinstance(obj, list):
            return [_nan_to_none(v) for v in obj]
        return obj

    def _sum_recorded_elapsed_s(obj) -> float:
        total = 0.0
        if isinstance(obj, dict):
            if "elapsed_total_s" in obj and isinstance(obj["elapsed_total_s"], (int, float)):
                total += float(obj["elapsed_total_s"])
            elif "elapsed_s" in obj and isinstance(obj["elapsed_s"], (int, float)):
                total += float(obj["elapsed_s"])
            for v in obj.values():
                total += _sum_recorded_elapsed_s(v)
        elif isinstance(obj, list):
            for v in obj:
                total += _sum_recorded_elapsed_s(v)
        return total

    print("[6/7] Writing JSON and summary CSV...", flush=True)
    payload = {
        "meta": {
            "aggregation_elapsed_s": float(time.perf_counter() - t_all),
            "sum_recorded_instance_elapsed_s": 0.0,
            "workers_n12": args.workers_n12,
            "workers_n10": args.workers_n10,
            "workers_mpo": args.workers_mpo,
            "mpo_max_err_S_0.5": float(max_dS),
            "mpo_max_err_C_beta": float(max_dC),
            "mpo_max_err_B_zfree": float(max_dZ),
        },
        "prop3_verification": prop3_rows,
        "optimizer_check": opt_check,
        "exp1_summary": exp1_summary,
        "exp1_raw": exp1_raw,
        "exp5_global": exp5_global,
        "exp5_summary": exp5_summary,
        "exp5_raw": exp5_raw,
        "r6_scaling_summary": r6_summary,
        "temp_n10_summary": temp10_summary,
        "temp_n12_raw": temp12_raw,
        "alpha_sweep": alpha_raw,
        "mpo_scaling": mpo_raw,
    }
    payload["meta"]["sum_recorded_instance_elapsed_s"] = _sum_recorded_elapsed_s(payload)

    json_path = args.out_dir / "benchmark_v2.json"
    json_path.write_text(json.dumps(_nan_to_none(payload), indent=2, allow_nan=False), encoding="utf-8")

    csv_path = args.out_dir / "benchmark_v2_summary.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow([
            "Section", "Regime", "Model", "N_inst",
            "Exact_0.5", "Basis_Tr", "Basis_Raw", "ZFree", "Ours_0.5", "Ratio_0.5_med",
            "Exact_inf", "I_LR", "Wolf_Op", "Ours_inf", "Ratio_inf_med",
        ])
        for bk, mmap in exp1_summary.items():
            for m, a in mmap.items():
                w.writerow([
                    "Exp1", bk, m, a["n_instances"],
                    f"{a['exact']['0.5']['mean']:.4f}", f"{a['B_basis']['mean']:.4f}",
                    f"{a['B_basis_raw']['mean']:.4f}", f"{a['B_cor1_zfree']['mean']:.4f}",
                    f"{a['ours_best']['0.5']['mean']:.4f}", f"{a['ratio']['0.5']['median']:.3f}",
                    f"{a['exact']['inf']['mean']:.4f}", f"{a['I_LR']['mean']:.4f}",
                    f"{a['B_wolf_op']['mean']:.4f}", f"{a['ours_best']['inf']['mean']:.4f}",
                    f"{a['ratio']['inf']['median']:.3f}",
                ])
        for t, a in exp5_summary.items():
            w.writerow([
                "Exp5", "rand_beta", t, a["n_instances"],
                f"{a['exact']['0.5']['mean']:.4f}", f"{a['B_basis']['mean']:.4f}",
                f"{a['B_basis_raw']['mean']:.4f}", f"{a['B_cor1_zfree']['mean']:.4f}",
                f"{a['ours_best']['0.5']['mean']:.4f}", f"{a['ratio']['0.5']['median']:.3f}",
                f"{a['exact']['inf']['mean']:.4f}", f"{a['I_LR']['mean']:.4f}",
                f"{a['B_wolf_op']['mean']:.4f}", f"{a['ours_best']['inf']['mean']:.4f}",
                f"{a['ratio']['inf']['median']:.3f}",
            ])

    print(f"[7/7] Saved {json_path} and {csv_path} in {time.perf_counter() - t_all:.1f}s.", flush=True)
    print(
        f"      Exp5 global: med_ours={exp5_global['median_ratio_0.5']:.4f}, "
        f"med_basis={exp5_global['median_basis_ratio_0.5']:.4f}, "
        f"ours>vol={exp5_global['n_ours_gt_vol']}/500, basis>vol={exp5_global['n_basis_gt_vol']}/500, "
        f"min_margin={exp5_global['min_margin']:.4f}",
        flush=True,
    )
    if args.compare_canonical:
        canonical_path = SCRIPT_DIR.parent / "results" / "benchmark_v2.json"
        canon = json.loads(canonical_path.read_text(encoding="utf-8"))
        repro = json.loads(json_path.read_text(encoding="utf-8"))
        for key in ("median_ratio_0.5", "median_basis_ratio_0.5", "min_margin"):
            diff = abs(repro["exp5_global"][key] - canon["exp5_global"][key])
            assert diff < 1e-8, f"Canonical mismatch on exp5_global.{key}: diff={diff:.3e}"
        assert repro["exp5_global"]["violations"] == 0
        print(f"      Canonical comparison PASSED against {canonical_path}.", flush=True)


if __name__ == "__main__":
    main()
