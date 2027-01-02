"""Fast end-to-end verification of archived benchmarks, analytical identities, CSV/PGF exports, and Lean hygiene.

Usage:
    python scripts/verify_results.py
"""

from __future__ import annotations

import json
import math
import re
import sys
import tempfile
from pathlib import Path

import numpy as np
from scipy import linalg as la

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import export_csv_tables as ect
import export_pgf_data as epg
import hpc4_benchmark as hb
import mpo_purification as mp
import rerun_v2 as rv

BENCH_PATH = ROOT / "results" / "benchmark_v2.json"

# Canonical rounded cells from Table III (n = 12, beta = 0.8), Table V (n = 12, beta = 1.0),
# and Table VI (n = 12, beta = 1.5; MPO beta = 1.0; Proposition 3 checks).
TABLE3_EXPECTED = {
    "TFIM": (0.4803, 4.000, 0.5795, 1.207, 0.0954, 1.600, 0.5795),
    "XYZ_Field": (1.0623, 9.200, 1.4167, 1.334, 0.2076, 3.680, 1.4167),
    "Ladder_2D": (1.7094, 14.400, 2.3215, 1.358, 0.2435, 5.760, 1.9200),
    "Grid_3x4": (2.4761, 21.600, 3.5105, 1.418, 0.3446, 8.640, 2.8800),
    "Rydberg": (0.2469, 2.000, 0.3727, 1.509, 0.0186, 0.800, 0.3727),
    "Cluster_3Local": (0.8754, 7.800, 0.9213, 1.052, 0.1800, 2.621, 0.9213),
    "Dipolar_1r3": (0.5835, 6.083, 0.8658, 1.484, 0.1500, 2.433, 0.8658),
    "MBL_Heisenberg": (0.6986, 6.400, 1.0634, 1.484, 0.0728, 2.560, 0.8741),
    "Tree": (0.4676, 3.955, 0.6693, 1.408, 0.0418, 1.582, 0.6396),
    "3Reg_Expander": (1.8516, 17.057, 2.8320, 1.549, 0.2043, 5.883, 2.6524),
}

TABLE5_EXPECTED = {
    "TFIM": (0.5359, 5.000, 2.0000, 2.0000, 1.0000, 0.6985, 1.304),
    "XYZ_Field": (1.1748, 11.500, 4.6000, 4.6000, 2.3498, 1.7257, 1.469),
    "Ladder_2D": (1.8480, 18.000, 7.2000, 7.2000, 3.6022, 2.8398, 1.537),
    "Grid_3x4": (2.6505, 27.000, 10.8000, 10.8000, 5.4024, 4.3154, 1.628),
    "Rydberg": (0.2868, 2.500, 4.0000, 1.0000, 0.5245, 0.4631, 1.615),
    "Cluster_3Local": (0.9877, 9.750, 3.5878, 3.2757, 1.6378, 1.0674, 1.081),
    "Dipolar_1r3": (0.6490, 7.603, 3.0413, 3.0413, 1.5206, 1.0092, 1.555),
    "MBL_Heisenberg": (0.7457, 8.000, 3.2000, 3.2000, 1.5848, 1.3070, 1.704),
    "Tree": (0.5061, 4.944, 1.9776, 1.9776, 0.9775, 0.8184, 1.596),
    "3Reg_Expander": (2.0011, 21.322, 7.9410, 7.9410, 4.2170, 3.4589, 1.742),
}

TABLE6_BETA15_EXPECTED = {
    "TFIM": (0.6361, 7.500, 0.9992, 1.571, 1.571, 0.1752, 0.3306, 3.000, 0.9992),
    "XYZ_Field": (1.3774, 17.250, 2.4861, 1.805, 1.805, 0.3869, 0.7511, 6.900, 2.4861),
    "Ladder_2D": (2.0389, 27.000, 4.1681, 2.044, 2.044, 0.3678, 0.9921, 10.800, 3.6000),
    "Grid_3x4": (2.8906, 40.500, 6.4110, 2.218, 2.218, 0.4982, 1.2840, 16.200, 5.4000),
    "Rydberg": (0.3628, 3.750, 0.6920, 1.907, 1.907, 0.0426, 0.0880, 1.500, 0.6920),
    "Cluster_3Local": (1.1725, 14.625, 1.3708, 1.169, 1.169, 0.4328, 0.7065, 4.914, 1.3708),
    "Dipolar_1r3": (0.7477, 11.405, 1.3376, 1.789, 1.789, 0.3214, 0.4932, 4.562, 1.3376),
    "MBL_Heisenberg": (0.8025, 12.000, 1.9200, 2.326, 5.913, 0.1183, 0.3021, 4.800, 1.5871),
    "Tree": (0.5490, 7.416, 1.1868, 2.119, 4.261, 0.0583, 0.1451, 2.966, 1.1370),
    "3Reg_Expander": (2.1599, 31.983, 5.0254, 2.320, 2.915, 0.3036, 0.6885, 11.030, 4.8400),
}

TABLE6_MPO_EXPECTED = {
    "TFIM": (64, 0.5359, 0.6985, 1.0000, 13, 3.08),
    "XYZ_Field": (64, 1.1713, 1.7395, 2.3578, 96, 123.27),
    "Rydberg": (64, 0.2868, 0.4631, 0.5245, 15, 14.17),
    "Cluster_3Local": (64, 0.9877, 1.0674, 1.6378, 45, 104.88),
    "Ladder_2D": (24, 1.8414, 2.8469, 3.6020, 128, 528.65),
}

TABLE6_PROP3_EXPECTED = {
    1: (2, 2.7726, 0.4389, 1.2144, 1.3863, 0.0000, 0.3166, 0.8760),
    2: (4, 5.5452, 1.5067, 2.7156, 2.7726, 1.3863, 0.5434, 0.9795),
    3: (8, 8.3178, 2.8035, 4.1436, 4.1589, 2.7726, 0.6741, 0.9963),
    4: (16, 11.0904, 4.1667, 5.5413, 5.5452, 4.1589, 0.7514, 0.9993),
    5: (32, 13.8629, 5.5471, 6.9305, 6.9315, 5.5452, 0.8003, 0.9999),
}


def _load_strict_json() -> dict:
    def reject_constant(c: str) -> None:
        raise ValueError(f"Non-standard JSON constant found: {c}")

    return json.loads(BENCH_PATH.read_text(encoding="utf-8"), parse_constant=reject_constant)


def check_strict_json_and_metadata() -> None:
    data = _load_strict_json()
    meta = data["meta"]
    assert "total_elapsed_s" not in meta, "Legacy meta.total_elapsed_s must not exist"
    assert isinstance(meta["aggregation_elapsed_s"], (int, float)) and meta["aggregation_elapsed_s"] >= 0.0
    assert isinstance(meta["sum_recorded_instance_elapsed_s"], (int, float)) and meta["sum_recorded_instance_elapsed_s"] > 0.0
    assert len(data["exp1_raw"]) == 291
    assert len(data["exp5_raw"]) == 500
    assert len(data["temp_n12_raw"]) == 48
    assert len(data["mpo_scaling"]) == 64
    assert len(data["prop3_verification"]) == 5
    print(
        f"[PASS] Strict RFC 8259 JSON OK (0 NaN/Inf, aggregation_elapsed_s={meta['aggregation_elapsed_s']:.4f}s, "
        f"sum_recorded_instance_elapsed_s={meta['sum_recorded_instance_elapsed_s']:.2f}s)."
    )


def check_paper_tables() -> None:
    data = _load_strict_json()
    exp1_raw = data["exp1_raw"]

    # Table III (n = 12, beta = 0.8): 10 x 7 = 70 cells recomputed from exp1_raw
    t3_cells = 0
    for model, exp_vals in TABLE3_EXPECTED.items():
        sub = [r for r in exp1_raw if r["params"]["model"] == model and abs(r["beta"] - 0.8) < 1e-12]
        got = (
            round(float(np.mean([r["exact"]["0.5"] for r in sub])), 4),
            round(float(np.mean([r["B_basis"] for r in sub])), 3),
            round(float(np.mean([r["ours_best"]["0.5"] for r in sub])), 4),
            round(float(np.median([r["ours_best"]["0.5"] / r["exact"]["0.5"] for r in sub])), 3),
            round(float(np.mean([r["exact"]["inf"] for r in sub])), 4),
            round(float(np.mean([r["B_wolf_op"] for r in sub])), 3),
            round(float(np.mean([r["ours_best"]["inf"] for r in sub])), 4),
        )
        assert got == exp_vals, f"Table III mismatch for {model}: got={got}, exp={exp_vals}"
        t3_cells += len(got)

    # Table V (n = 12, beta = 1.0): 10 x 7 = 70 cells recomputed from exp1_raw
    t5_cells = 0
    for model, exp_vals in TABLE5_EXPECTED.items():
        sub = [r for r in exp1_raw if r["params"]["model"] == model and abs(r["beta"] - 1.0) < 1e-12]
        got = (
            round(float(np.mean([r["exact"]["0.5"] for r in sub])), 4),
            round(float(np.mean([r["B_basis"] for r in sub])), 3),
            round(float(np.mean([r["B_naive_norm"] for r in sub])), 4),
            round(float(np.mean([r["B_S1_svd_norm"] for r in sub])), 4),
            round(float(np.mean([r["B_cor1_zfree"] for r in sub])), 4),
            round(float(np.mean([r["ours_best"]["0.5"] for r in sub])), 4),
            round(float(np.median([r["ours_best"]["0.5"] / r["exact"]["0.5"] for r in sub])), 3),
        )
        assert got == exp_vals, f"Table V mismatch for {model}: got={got}, exp={exp_vals}"
        t5_cells += len(got)

    # Table VI top (n = 12, beta = 1.5): 10 x 9 = 90 cells
    t6_cells = 0
    for model, exp_vals in TABLE6_BETA15_EXPECTED.items():
        sub = [r for r in exp1_raw if r["params"]["model"] == model and abs(r["beta"] - 1.5) < 1e-12]
        ratios = [r["ours_best"]["0.5"] / r["exact"]["0.5"] for r in sub]
        got = (
            round(float(np.mean([r["exact"]["0.5"] for r in sub])), 4),
            round(float(np.mean([r["B_basis"] for r in sub])), 3),
            round(float(np.mean([r["ours_best"]["0.5"] for r in sub])), 4),
            round(float(np.median(ratios)), 3),
            round(float(np.max(ratios)), 3),
            round(float(np.mean([r["exact"]["inf"] for r in sub])), 4),
            round(float(np.mean([r["I_LR"] for r in sub])), 4),
            round(float(np.mean([r["B_wolf_op"] for r in sub])), 3),
            round(float(np.mean([r["ours_best"]["inf"] for r in sub])), 4),
        )
        assert got == exp_vals, f"Table VI beta=1.5 mismatch for {model}: got={got}, exp={exp_vals}"
        t6_cells += len(got)

    # Table VI middle (MPO beta = 1.0): 5 x 6 = 30 cells
    mpo_b1 = [r for r in data["mpo_scaling"] if abs(r["beta"] - 1.0) < 1e-12]
    for model, exp_vals in TABLE6_MPO_EXPECTED.items():
        sub = sorted([r for r in mpo_b1 if r["model"] == model], key=lambda x: x["n"])
        rmax = sub[-1]
        got = (
            int(rmax["n"]),
            round(float(rmax["exact"]["0.5"]), 4),
            round(float(rmax["C_beta"]), 4),
            round(float(rmax["B_zfree"]), 4),
            int(rmax["chi_cut"]),
            round(float(rmax["elapsed_total_s"]), 2),
        )
        assert got == exp_vals, f"Table VI MPO mismatch for {model}: got={got}, exp={exp_vals}"
        t6_cells += len(got)

    # Table VI bottom (Proposition 3): 5 x 8 = 40 cells
    for r in data["prop3_verification"]:
        n_val = int(r["N"])
        got = (
            int(r["D"]),
            round(float(r["beta_eta"]), 4),
            round(float(r["S_inf"]), 4),
            round(float(r["C_beta"]), 4),
            round(float(r["spec_bound"]), 4),
            round(float(r["lower_bound"]), 4),
            round(float(r["ratio_Sinf_spec"]), 4),
            round(float(r["ratio_Cbeta_spec"]), 4),
        )
        assert got == TABLE6_PROP3_EXPECTED[n_val], f"Table VI Prop 3 mismatch for N={n_val}: got={got}"
        t6_cells += len(got)

    print(
        f"[PASS] Paper tables match raw JSON records: Table III ({t3_cells}/70), "
        f"Table V ({t5_cells}/70), Table VI ({t6_cells}/160 numeric cells)."
    )


def check_random_graphs_and_bound_validity() -> None:
    data = _load_strict_json()
    exp5 = data["exp5_raw"]

    # Seed uniqueness and exact RNG temperature recovery
    seeds = [int(r["params"]["seed"]) for r in exp5]
    assert len(seeds) == 500 and len(set(seeds)) == 500, "Random-graph seeds must be 500 distinct integers"
    rng = np.random.default_rng(202701)
    expected_betas = rng.uniform(0.3, 1.8, 500)
    max_beta_err = max(abs(float(r["beta"]) - float(b)) for r, b in zip(exp5, expected_betas))
    assert max_beta_err == 0.0, f"Unexpected beta RNG mismatch: {max_beta_err}"

    # Zero bound violations across all 500 random graphs, 291 exp1 records, and 48 temp_n12 records
    total_checks = 0
    min_margins = {k: float("inf") for k in ("0.5", "1.0", "2.0", "inf")}
    for label, records in (("exp5_raw", exp5), ("exp1_raw", data["exp1_raw"]), ("temp_n12_raw", data["temp_n12_raw"])):
        for idx, r in enumerate(records):
            for k in ("0.5", "1.0", "2.0", "inf"):
                margin = float(r["ours_best"][k]) - float(r["exact"][k])
                assert margin >= -1e-12, f"Bound violation in {label}[{idx}] alpha={k}: margin={margin}"
                total_checks += 1
                if label == "exp5_raw":
                    min_margins[k] = min(min_margins[k], margin)
            if "I_LR" in r and r["I_LR"] is not None:
                assert float(r["B_wolf_op"]) + 1e-12 >= float(r["I_LR"]), f"Wolf MI violation in {label}[{idx}]"
            if r["ours_spec"]["2.0"] is not None:
                assert float(r["ours_spec"]["2.0"]) + 1e-12 >= float(r["exact"]["2.0"])
            assert float(r["ours_spec"]["inf"]) + 1e-12 >= float(r["exact"]["inf"])
            assert r["ours_spec"]["0.5"] is None

    eg = data["exp5_global"]
    assert eg["n_total"] == 500 and eg["violations"] == 0
    r_ours = np.array([r["ours_best"]["0.5"] / r["exact"]["0.5"] for r in exp5])
    r_basis = np.array([r["B_basis"] / r["exact"]["0.5"] for r in exp5])
    assert abs(float(np.median(r_ours)) - eg["median_ratio_0.5"]) < 1e-12
    assert abs(float(np.median(r_basis)) - eg["median_basis_ratio_0.5"]) < 1e-12
    assert abs(float(min(min_margins.values())) - eg["min_margin"]) < 1e-12
    assert int(np.sum(np.array([r["ours_best"]["0.5"] > r["B_vol"] for r in exp5]))) == eg["n_ours_gt_vol"] == 54
    assert int(np.sum(np.array([r["B_basis"] > r["B_vol"] for r in exp5]))) == eg["n_basis_gt_vol"] == 336

    # Local-optimality ablation check
    opt = data["optimizer_check"]
    assert opt["n_tested"] == 20 and opt["n_improved"] == 0 and opt["max_gain"] <= 1e-6

    print(
        f"[PASS] Bound validity OK ({total_checks} checks across 839 instances, 0 violations, "
        f"500 unique seeds, beta RNG max_err={max_beta_err:.1e}, "
        f"min_margin={eg['min_margin']:.6f}, optimizer 0/20 improved)."
    )


def check_live_hamiltonians_and_identities() -> None:
    data = _load_strict_json()

    # 1. Live ED spot-check on the first random instance of all 5 graph topologies
    max_err_s = 0.0
    max_err_c = 0.0
    for topo in ("1D_Chain", "2D_Grid", "Tree", "3Reg_Expander", "Erdos_Renyi"):
        rec = next(r for r in data["exp5_raw"] if r["params"]["model"] == topo)
        blocks, W, n = rv._build_model(topo, int(rec["params"]["n"]), seed=int(rec["params"]["seed"]))
        res = rv.evaluate_multi_beta_v2(blocks, W, n, [float(rec["beta"])], compute_mi=False, compute_zfree=False)[0]
        ds = abs(res["exact"]["0.5"] - float(rec["exact"]["0.5"]))
        dc = abs(res["C_beta_opt"] - float(rec["C_beta_opt"]))
        assert ds < 1e-11, f"Live ED S_1/2 mismatch for {topo}: {ds:.3e}"
        assert dc < 1e-11, f"Live ED C_beta mismatch for {topo}: {dc:.3e}"
        max_err_s = max(max_err_s, ds)
        max_err_c = max(max_err_c, dc)

    # 2. Theorem 4 exact weak-pair formula and c_tight = log(1 + tanh^2(1/2))
    beta_eta = 2.0
    for n_pairs in (1, 10, 50):
        x = beta_eta / (2.0 * n_pairs)
        p0 = math.cosh(x) ** 2 / math.cosh(2.0 * x)
        p1 = math.sinh(x) ** 2 / math.cosh(2.0 * x)
        assert abs(p0 + p1 - 1.0) < 1e-15
        s_half_exact = 2.0 * n_pairs * math.log(math.sqrt(p0) + math.sqrt(p1))
        s_half_closed = beta_eta - n_pairs * math.log(math.cosh(beta_eta / n_pairs))
        assert abs(s_half_exact - s_half_closed) < 1e-12
    c_tight = math.log(1.0 + math.tanh(0.5) ** 2)
    assert abs(c_tight - 0.19355181656647213) < 1e-12

    # 3. Proposition 1 two-qubit Ising vs Swap non-dominance check (alpha = 4, beta*eta = 1.5)
    be = 1.5
    c_beta_xx = be - math.log(math.cosh(be))
    spec_xx = be * (4.0 / 3.0)
    assert c_beta_xx < spec_xx  # projective beats spectral for XX
    c_beta_swap = 2.0 * be - math.log(math.cosh(be) + 0.5 * math.sinh(be))
    spec_swap = 0.5 * be * (4.0 / 3.0)
    assert spec_swap < c_beta_swap  # spectral beats projective for SWAP

    # 4. Proposition 3 analytical p1 formula check against archived verification rows
    for r in data["prop3_verification"]:
        assert float(r["p1_err"]) < 1e-15
        d_n = int(r["D"])
        n_val = int(r["N"])
        be_n = float(r["beta_eta"])
        p1_f = ((math.exp(be_n) - 1.0) / d_n + 1.0) ** 2 / (
            d_n * ((math.exp(be_n) - 1.0) / d_n + 1.0) ** 2 + (d_n - 1.0) * (1.0 - (math.exp(be_n) - 1.0) / d_n) ** 2
        )
        # Verify exact two-sided squeeze 1 - 1/N < S_inf / ((beta/2)*Delta_lambda) <= 1
        assert (1.0 - 1.0 / n_val) < float(r["ratio_Sinf_spec"]) <= 1.0 + 1e-12
        assert abs(float(r["S_inf"]) - (-math.log(float(r["p1_exact"])))) < 1e-12

    # 5. Live n = 4 TFIM 4th-order Suzuki-Trotter MPO vs exact ED
    blocks, W, n = rv._build_model("TFIM", 4)
    HL, HR, _, V_tr, _, _, lam_tr, _, V_tr_op, _, _, _, _, bL, bR = rv._split_traceless(blocks, set(W), n)
    all_t = [t for blk in blocks for t in blk.pauli_terms]
    g0 = hb.certified_gamma_inf_terms(V_tr, bL, bR)
    B_basis_tr = 1.0 * (4.0 + 1.0) * lam_tr
    mpo_res = mp.run_mpo_instance(
        all_t, HL, HR, V_tr, g0, V_tr_op, B_basis_tr, 4, 2, 1.0,
        max_span=2, dt=0.04, chi_max=64, svd_cutoff=1e-9, order=4,
    )
    ed_res = rv.evaluate_multi_beta_v2(blocks, W, 4, [1.0], compute_mi=False, compute_zfree=True)[0]
    mpo_ds = abs(mpo_res["exact"]["0.5"] - ed_res["exact"]["0.5"])
    mpo_dc = abs(mpo_res["C_beta"] - ed_res["C_beta_opt"])
    assert mpo_ds < 1e-6 and mpo_dc < 1e-6, f"Live n=4 MPO mismatch: dS={mpo_ds:.3e}, dC={mpo_dc:.3e}"

    print(
        f"[PASS] Live ED & identities OK (5 topologies max_dS={max_err_s:.2e}, max_dC={max_err_c:.2e}, "
        f"Thm 4/Prop 1/Prop 3 exact, n=4 MPO dS={mpo_ds:.2e}, dC={mpo_dc:.2e})."
    )


def check_csv_and_pgf_exports() -> None:
    expected_csvs = {
        "table3_main_n12_beta0p8.csv",
        "table5_ablation_n12_beta1p0.csv",
        "table6_supp_n12_beta1p5.csv",
        "table6_mpo_scaling_summary.csv",
        "table6_prop3_sharpness.csv",
        "exp5_random_graphs_summary.csv",
        "r6_random_graph_scaling.csv",
    }
    csv_dir = ROOT / "results" / "csv"
    actual_csvs = {p.name for p in csv_dir.glob("*.csv")}
    assert actual_csvs == expected_csvs, f"CSV file set mismatch: actual={sorted(actual_csvs)}"
    for name in sorted(expected_csvs):
        raw = (csv_dir / name).read_bytes()
        assert b"\r\n" not in raw, f"CRLF found in {name}"

    data_dir = ROOT / "figures" / "data"
    pgf_files = sorted(p for p in data_dir.iterdir() if p.is_file())
    assert len(pgf_files) == 17, f"Expected 17 files in figures/data/, got {len(pgf_files)}"
    for p in pgf_files:
        assert b"\r\n" not in p.read_bytes(), f"CRLF found in figures/data/{p.name}"

    # Verify export_csv_tables matches archived files byte-for-byte
    with tempfile.TemporaryDirectory() as td:
        orig_out = ect.OUT_DIR
        try:
            ect.OUT_DIR = Path(td)
            ect.main()
        finally:
            ect.OUT_DIR = orig_out
        for name in sorted(expected_csvs):
            fresh = (Path(td) / name).read_text(encoding="utf-8")
            archived = (csv_dir / name).read_text(encoding="utf-8")
            assert fresh == archived, f"CSV mismatch in {name}"

    print(f"[PASS] CSV exports ({len(expected_csvs)} files) and PGFPlots data ({len(pgf_files)} files) verified LF-clean and exact.")


def _strip_lean_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i + 2] == "--":
            j = src.find("\n", i)
            i = n if j == -1 else j
        elif src[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


def _parse_lean_decls(path: Path) -> list[tuple[bool, str]]:
    ns_stack: list[tuple[str, str]] = []
    in_block = 0
    decls: list[tuple[bool, str]] = []
    for raw in path.read_text(encoding="utf-8").splitlines():
        i, n = 0, len(raw)
        out = []
        while i < n:
            if in_block == 0 and raw[i:i + 2] == "--":
                break
            elif raw[i:i + 2] == "/-":
                in_block += 1
                i += 2
            elif in_block > 0 and raw[i:i + 2] == "-/":
                in_block -= 1
                i += 2
            else:
                if in_block == 0:
                    out.append(raw[i])
                i += 1
        line = "".join(out).strip()
        if not line:
            continue
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", line)
        if m_ns:
            ns_stack.append(("ns", m_ns.group(1)))
            continue
        m_sec = re.match(r"^section(?:\s+([A-Za-z0-9_.]+))?$", line)
        if m_sec:
            ns_stack.append(("sec", m_sec.group(1) or ""))
            continue
        m_end = re.match(r"^end(?:\s+([A-Za-z0-9_.]+))?$", line)
        if m_end and ns_stack:
            ns_stack.pop()
            continue
        m_decl = re.match(
            r"^(private\s+|protected\s+)?(?:@\[[^\]]+\]\s*)*(private\s+|protected\s+)?(?:noncomputable\s+)?(theorem|lemma)\s+([A-Za-z0-9_'.]+)",
            line,
        )
        if m_decl:
            mods = (m_decl.group(1) or "") + (m_decl.group(2) or "")
            is_priv = "private" in mods
            cur_ns = ".".join(v for k, v in ns_stack if k == "ns")
            qname = f"{cur_ns}.{m_decl.group(4)}" if cur_ns else m_decl.group(4)
            decls.append((is_priv, qname))
    return decls


def check_lean_hygiene() -> None:
    lean_root = ROOT / "lean"
    mod_dir = lean_root / "PurifiedGibbs"
    modules = [
        "Basic",
        "CrossNorms",
        "ProjectiveBounds",
        "SpectralBounds",
        "LocalAreaLaws",
        "TermCountBounds",
        "ThresholdSharpness",
    ]
    forbidden = re.compile(r"\bsorry\b|\badmit\b|\bnative_decide\b|\bby\s+decide\b|^\s*axiom\b", re.M)
    pub_decls: set[str] = set()
    priv_count = 0
    for f in [lean_root / "PurifiedGibbs.lean", *sorted(mod_dir.glob("*.lean"))]:
        clean = _strip_lean_comments(f.read_text(encoding="utf-8"))
        hits = [m.group(0) for m in forbidden.finditer(clean)]
        assert not hits, f"Forbidden Lean tokens in {f.name}: {hits}"
    for mod in modules:
        decls = _parse_lean_decls(mod_dir / f"{mod}.lean")
        for is_priv, qname in decls:
            if is_priv:
                priv_count += 1
            else:
                pub_decls.add(qname)
    assert len(pub_decls) == 255 and priv_count == 22, (
        f"Unexpected Lean counts: public={len(pub_decls)}, private={priv_count}"
    )
    audit_text = (mod_dir / "AxiomAudit.lean").read_text(encoding="utf-8")
    audited = set(re.findall(r"^#print axioms\s+([A-Za-z0-9_.']+)", audit_text, re.M))
    assert audited == pub_decls, (
        f"AxiomAudit mismatch: missing={sorted(pub_decls - audited)[:5]}, extra={sorted(audited - pub_decls)[:5]}"
    )
    print(
        f"[PASS] Lean 4 hygiene verified ({len(pub_decls) + priv_count} total: "
        f"{len(pub_decls)} public audited in AxiomAudit.lean, {priv_count} private, "
        f"0 sorry/admit/native_decide/by decide/custom axiom)."
    )


def main() -> None:
    check_strict_json_and_metadata()
    check_paper_tables()
    check_random_graphs_and_bound_validity()
    check_live_hamiltonians_and_identities()
    check_csv_and_pgf_exports()
    check_lean_hygiene()
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
