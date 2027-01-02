#!/usr/bin/env python3
"""Standalone fourth-order Suzuki-Trotter MPO scaling runner up to n = 64 qubits.

Cross-checks MPO estimates against exact diagonalization for n <= 12 and saves
incremental checkpoints to results/ckpt_v2/mpo_scaling.json.
"""

from __future__ import annotations

import argparse
import gc
import json
import sys
import time
from pathlib import Path
from typing import Dict, List

import numpy as np
from scipy import linalg as la

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import hpc4_benchmark as hb
import mpo_purification as mp
import rerun_v2 as rv


def run_one_mpo(model: str, n: int, beta: float, exp1_map: dict) -> dict:
    blocks, W, n = rv._build_model(model, n)
    HL, HR, _, V_tr, _, _, lam_tr, _, V_tr_op, _, _, _, _, bL, bR = rv._split_traceless(blocks, set(W), n)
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

    # Cross-check against exact ED at n in (4, 6, 8, 10) and stored exp1_n12.json
    if n in (4, 6, 8, 10):
        ed = rv.evaluate_multi_beta_v2(blocks, W, n, [beta], compute_mi=False, compute_zfree=True)[0]
        res["ed_S_0.5"] = ed["exact"]["0.5"]
        res["ed_S_inf"] = ed["exact"]["inf"]
        res["ed_C_beta"] = ed["C_beta_opt"]
        res["ed_B_zfree"] = ed["B_cor1_zfree"]
        res["err_S_0.5"] = abs(res["exact"]["0.5"] - ed["exact"]["0.5"])
        res["err_C_beta"] = abs(res["C_beta"] - ed["C_beta_opt"])
        res["err_B_zfree"] = abs(res["B_zfree"] - ed["B_cor1_zfree"])
        res["ed_elapsed_s"] = ed["elapsed_s"]
    elif n == 12 and (model, beta) in exp1_map:
        ed = exp1_map[(model, beta)]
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


def main() -> None:
    parser = argparse.ArgumentParser(description="Standalone 4th-order Suzuki-Trotter MPO scaling runner.")
    parser.add_argument("--out-dir", type=Path, default=SCRIPT_DIR.parent / "results" / "repro")
    args = parser.parse_args()
    canonical_dir = SCRIPT_DIR.parent / "results"
    results_dir = args.out_dir
    results_dir.mkdir(parents=True, exist_ok=True)
    ckpt_dir = results_dir / "ckpt_v2"
    ckpt_dir.mkdir(parents=True, exist_ok=True)
    exp1_ckpt = ckpt_dir / "exp1_n12.json"
    if exp1_ckpt.exists():
        exp1 = json.loads(exp1_ckpt.read_text(encoding="utf-8"))
    elif (results_dir / "benchmark_v2.json").exists():
        exp1 = json.loads((results_dir / "benchmark_v2.json").read_text(encoding="utf-8"))["exp1_raw"]
    else:
        exp1 = json.loads((canonical_dir / "benchmark_v2.json").read_text(encoding="utf-8"))["exp1_raw"]
    exp1_map = {
        (r["params"]["model"], float(r["params"]["beta"])): r
        for r in exp1
        if r["params"].get("seed") is None
    }
    del exp1
    gc.collect()

    tasks = []
    for m in ("TFIM", "XYZ_Field"):
        for beta in (0.8, 1.0):
            for n_val in (4, 6, 8, 10, 12, 16, 24, 32, 48, 64):
                tasks.append((m, n_val, beta))
    for m in ("Rydberg", "Cluster_3Local"):
        for n_val in (6, 8, 10, 12, 16, 24, 32, 48, 64):
            tasks.append((m, n_val, 1.0))
    for n_val in (4, 8, 12, 16, 20, 24):
        tasks.append(("Ladder_2D", n_val, 1.0))

    out_path = ckpt_dir / "mpo_scaling.json"
    done_rows: List[dict] = []
    if out_path.exists():
        done_rows = json.loads(out_path.read_text(encoding="utf-8"))
    done_keys = {(r["model"], int(r["n"]), float(r["beta"])) for r in done_rows}

    t0 = time.perf_counter()
    for idx, (m, n_val, beta) in enumerate(tasks, 1):
        if (m, n_val, beta) in done_keys:
            continue
        r = run_one_mpo(m, n_val, beta, exp1_map)
        done_rows.append(r)
        out_path.write_text(json.dumps(done_rows), encoding="utf-8")
        err_str = f"errS={r['err_S_0.5']:.2e} errC={r['err_C_beta']:.2e}" if "err_S_0.5" in r else ""
        print(
            f"[{idx:2d}/{len(tasks)}] {m:14s} n={n_val:2d} b={beta:.1f} | "
            f"S1/2={r['exact']['0.5']:.4f} C_b={r['C_beta']:.4f} chi={r['chi_cut']:3d} "
            f"t={r['elapsed_total_s']:.2f}s {err_str}",
            flush=True,
        )

    max_dS = max(r["err_S_0.5"] for r in done_rows if "err_S_0.5" in r)
    max_dC = max(r["err_C_beta"] for r in done_rows if "err_C_beta" in r)
    max_dZ = max(r["err_B_zfree"] for r in done_rows if "err_B_zfree" in r)
    bench_path = results_dir / "benchmark_v2.json"
    if bench_path.exists():
        bench = json.loads(bench_path.read_text(encoding="utf-8"))
        bench["mpo_scaling"] = done_rows
        bench.setdefault("meta", {})["mpo_max_err_S_0.5"] = float(max_dS)
        bench["meta"]["mpo_max_err_C_beta"] = float(max_dC)
        bench["meta"]["mpo_max_err_B_zfree"] = float(max_dZ)
        bench_path.write_text(json.dumps(bench, indent=2), encoding="utf-8")
    print(f"DONE {len(done_rows)} MPO runs in {time.perf_counter()-t0:.1f}s | max err S1/2={max_dS:.2e}, C_b={max_dC:.2e}, Z-free={max_dZ:.2e}", flush=True)


if __name__ == "__main__":
    main()
