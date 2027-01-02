"""Export tidy CSV tables from results/benchmark_v2.json for reproducibility.

Usage:
    python scripts/export_csv_tables.py
"""

from __future__ import annotations

import csv
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
JSON_PATH = ROOT / "results" / "benchmark_v2.json"
OUT_DIR = ROOT / "results" / "csv"

MODEL_ORDER = [
    ("TFIM", "1D Critical TFIM"),
    ("XYZ_Field", "1D Chaotic XYZ+Field"),
    ("Ladder_2D", "2D Heisenberg Ladder (2x6)"),
    ("Grid_3x4", "2D Heisenberg Grid (3x4)"),
    ("Rydberg", "1D Rydberg Array"),
    ("Cluster_3Local", "3-Local Cluster-Ising"),
    ("Dipolar_1r3", "1D Long-Range Dipolar (1/r^3)"),
    ("MBL_Heisenberg", "Disordered Heisenberg (30 samples)"),
    ("Tree", "Weighted Tree (30 samples)"),
    ("3Reg_Expander", "Random 3-Regular (30 samples)"),
]

MPO_ORDER = [
    ("TFIM", "1D Critical TFIM"),
    ("XYZ_Field", "1D Chaotic XYZ+Field"),
    ("Rydberg", "1D Rydberg Array"),
    ("Cluster_3Local", "3-Local Cluster-Ising"),
    ("Ladder_2D", "2D Heisenberg Ladder"),
]

TOPO_ORDER = [
    ("1D_Chain", "1D Chain"),
    ("2D_Grid", "2D Grid"),
    ("Tree", "Tree"),
    ("3Reg_Expander", "Random 3-Regular"),
    ("Erdos_Renyi", "Erdos-Renyi"),
]


def write_csv(name: str, fieldnames: list[str], rows: list[dict[str, object]]) -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    path = OUT_DIR / name
    with path.open("w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fieldnames, lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    rel = path.relative_to(ROOT) if path.is_relative_to(ROOT) else path
    print(f"Wrote {rel} ({len(rows)} rows)")


def main() -> None:
    data = json.loads(JSON_PATH.read_text(encoding="utf-8"))

    # 1. Table III: n = 12, beta = 0.8 main benchmarks
    e08 = data["exp1_summary"]["beta_0.8"]
    t3_rows: list[dict[str, object]] = []
    for key, label in MODEL_ORDER:
        a = e08[key]
        t3_rows.append({
            "model_key": key,
            "model": label,
            "n_instances": int(a["n_instances"]),
            "exact_s_half": f"{a['exact']['0.5']['mean']:.4f}",
            "basis_bound": f"{a['B_basis']['mean']:.3f}",
            "ours_s_half": f"{a['ours_best']['0.5']['mean']:.4f}",
            "median_ratio_s_half": f"{a['ratio']['0.5']['median']:.3f}",
            "exact_s_inf": f"{a['exact']['inf']['mean']:.4f}",
            "mutual_info_LR": f"{a['I_LR']['mean']:.4f}",
            "wolf_mi": f"{a['B_wolf_op']['mean']:.3f}",
            "ours_s_inf": f"{a['ours_best']['inf']['mean']:.4f}",
            "median_ratio_s_inf": f"{a['ratio']['inf']['median']:.3f}",
        })
    write_csv(
        "table3_main_n12_beta0p8.csv",
        [
            "model_key", "model", "n_instances",
            "exact_s_half", "basis_bound", "ours_s_half", "median_ratio_s_half",
            "exact_s_inf", "mutual_info_LR", "wolf_mi", "ours_s_inf", "median_ratio_s_inf",
        ],
        t3_rows,
    )

    # 2. Table V: n = 12, beta = 1.0 ablation
    e10 = data["exp1_summary"]["beta_1"]
    t5_rows: list[dict[str, object]] = []
    for key, label in MODEL_ORDER:
        a = e10[key]
        t5_rows.append({
            "model_key": key,
            "model": label,
            "n_instances": int(a["n_instances"]),
            "exact_s_half": f"{a['exact']['0.5']['mean']:.4f}",
            "traceless_basis": f"{a['B_basis']['mean']:.3f}",
            "unrefined_cor1": f"{a['B_naive_norm']['mean']:.4f}",
            "traceless_norm": f"{a['B_S1_svd_norm']['mean']:.4f}",
            "scalable_zfree": f"{a['B_cor1_zfree']['mean']:.4f}",
            "shifted_c_beta": f"{a['ours_best']['0.5']['mean']:.4f}",
            "median_ratio_s_half": f"{a['ratio']['0.5']['median']:.3f}",
        })
    write_csv(
        "table5_ablation_n12_beta1p0.csv",
        [
            "model_key", "model", "n_instances",
            "exact_s_half", "traceless_basis", "unrefined_cor1",
            "traceless_norm", "scalable_zfree", "shifted_c_beta", "median_ratio_s_half",
        ],
        t5_rows,
    )

    # 3. Table VI (top): n = 12, beta = 1.5 supplementary benchmarks
    e15 = data["exp1_summary"]["beta_1.5"]
    t6_rows: list[dict[str, object]] = []
    for key, label in MODEL_ORDER:
        a = e15[key]
        t6_rows.append({
            "model_key": key,
            "model": label,
            "n_instances": int(a["n_instances"]),
            "exact_s_half": f"{a['exact']['0.5']['mean']:.4f}",
            "basis_bound": f"{a['B_basis']['mean']:.3f}",
            "ours_s_half": f"{a['ours_best']['0.5']['mean']:.4f}",
            "median_ratio_s_half": f"{a['ratio']['0.5']['median']:.3f}",
            "max_ratio_s_half": f"{a['ratio']['0.5']['max']:.3f}",
            "exact_s_inf": f"{a['exact']['inf']['mean']:.4f}",
            "mutual_info_LR": f"{a['I_LR']['mean']:.4f}",
            "wolf_mi": f"{a['B_wolf_op']['mean']:.3f}",
            "ours_s_inf": f"{a['ours_best']['inf']['mean']:.4f}",
        })
    write_csv(
        "table6_supp_n12_beta1p5.csv",
        [
            "model_key", "model", "n_instances",
            "exact_s_half", "basis_bound", "ours_s_half",
            "median_ratio_s_half", "max_ratio_s_half",
            "exact_s_inf", "mutual_info_LR", "wolf_mi", "ours_s_inf",
        ],
        t6_rows,
    )

    # 4. Table VI (middle): MPO scaling summary at beta = 1.0
    mpo_b1 = [r for r in data["mpo_scaling"] if abs(r["beta"] - 1.0) < 1e-12]
    mpo_rows: list[dict[str, object]] = []
    for key, label in MPO_ORDER:
        sub = sorted([r for r in mpo_b1 if r["model"] == key], key=lambda x: x["n"])
        n_min, n_max = int(sub[0]["n"]), int(sub[-1]["n"])
        rmax = sub[-1]
        ed_sub = [r for r in sub if "err_S_0.5" in r]
        max_ds = max(r["err_S_0.5"] for r in ed_sub)
        max_dc = max(r["err_C_beta"] for r in ed_sub)
        max_dz = max(r["err_B_zfree"] for r in ed_sub)
        mpo_rows.append({
            "model_key": key,
            "model": label,
            "n_min": n_min,
            "n_max": n_max,
            "s_half_nmax": f"{rmax['exact']['0.5']:.4f}",
            "c_beta_nmax": f"{rmax['C_beta']:.4f}",
            "zfree_nmax": f"{rmax['B_zfree']:.4f}",
            "chi_cut_nmax": int(rmax["chi_cut"]),
            "elapsed_total_s_nmax": f"{rmax['elapsed_total_s']:.2f}",
            "max_ed_err_s_half": f"{max_ds:.3e}",
            "max_ed_err_c_beta": f"{max_dc:.3e}",
            "max_ed_err_zfree": f"{max_dz:.3e}",
        })
    write_csv(
        "table6_mpo_scaling_summary.csv",
        [
            "model_key", "model", "n_min", "n_max",
            "s_half_nmax", "c_beta_nmax", "zfree_nmax", "chi_cut_nmax",
            "elapsed_total_s_nmax", "max_ed_err_s_half", "max_ed_err_c_beta", "max_ed_err_zfree",
        ],
        mpo_rows,
    )

    # 5. Table VI (bottom): Proposition 3 sharpness checks
    p3_rows: list[dict[str, object]] = []
    for r in data["prop3_verification"]:
        p3_rows.append({
            "N": int(r["N"]),
            "D": int(r["D"]),
            "beta_eta": f"{r['beta_eta']:.4f}",
            "p1_err": f"{r['p1_err']:.3e}",
            "exact_s_inf": f"{r['S_inf']:.4f}",
            "c_beta": f"{r['C_beta']:.4f}",
            "spec_bound": f"{r['spec_bound']:.4f}",
            "lower_bound": f"{r['lower_bound']:.4f}",
            "ratio_s_inf_spec": f"{r['ratio_Sinf_spec']:.4f}",
            "ratio_c_beta_spec": f"{r['ratio_Cbeta_spec']:.4f}",
        })
    write_csv(
        "table6_prop3_sharpness.csv",
        [
            "N", "D", "beta_eta", "p1_err", "exact_s_inf", "c_beta",
            "spec_bound", "lower_bound", "ratio_s_inf_spec", "ratio_c_beta_spec",
        ],
        p3_rows,
    )

    # 6. Random-graph ensemble summary (n = 10, 500 graphs)
    e5_rows: list[dict[str, object]] = []
    e5_sum = data["exp5_summary"]
    e5_raw = data["exp5_raw"]
    for key, label in TOPO_ORDER:
        a = e5_sum[key]
        sub = [r for r in e5_raw if r["params"]["model"] == key]
        b_ratios = [r["B_basis"] / r["exact"]["0.5"] for r in sub]
        b_ratios_sorted = sorted(b_ratios)
        mid = len(b_ratios_sorted) // 2
        b_med = 0.5 * (b_ratios_sorted[mid - 1] + b_ratios_sorted[mid]) if len(b_ratios_sorted) % 2 == 0 else b_ratios_sorted[mid]
        n_ours_vol = sum(1 for r in sub if r["ours_best"]["0.5"] > r["B_vol"])
        n_bas_vol = sum(1 for r in sub if r["B_basis"] > r["B_vol"])
        e5_rows.append({
            "topology_key": key,
            "topology": label,
            "n_instances": int(a["n_instances"]),
            "exact_s_half_mean": f"{a['exact']['0.5']['mean']:.4f}",
            "ours_s_half_mean": f"{a['ours_best']['0.5']['mean']:.4f}",
            "basis_s_half_mean": f"{a['B_basis']['mean']:.4f}",
            "median_ratio_ours": f"{a['ratio']['0.5']['median']:.4f}",
            "median_ratio_basis": f"{b_med:.4f}",
            "n_ours_gt_vol": int(n_ours_vol),
            "n_basis_gt_vol": int(n_bas_vol),
        })
    eg = data["exp5_global"]
    e5_rows.append({
        "topology_key": "Global_500",
        "topology": "All 500 Random Graphs",
        "n_instances": int(eg["n_total"]),
        "exact_s_half_mean": f"{sum(r['exact']['0.5'] for r in e5_raw) / len(e5_raw):.4f}",
        "ours_s_half_mean": f"{sum(r['ours_best']['0.5'] for r in e5_raw) / len(e5_raw):.4f}",
        "basis_s_half_mean": f"{sum(r['B_basis'] for r in e5_raw) / len(e5_raw):.4f}",
        "median_ratio_ours": f"{eg['median_ratio_0.5']:.4f}",
        "median_ratio_basis": f"{eg['median_basis_ratio_0.5']:.4f}",
        "n_ours_gt_vol": int(eg["n_ours_gt_vol"]),
        "n_basis_gt_vol": int(eg["n_basis_gt_vol"]),
    })
    write_csv(
        "exp5_random_graphs_summary.csv",
        [
            "topology_key", "topology", "n_instances",
            "exact_s_half_mean", "ours_s_half_mean", "basis_s_half_mean",
            "median_ratio_ours", "median_ratio_basis", "n_ours_gt_vol", "n_basis_gt_vol",
        ],
        e5_rows,
    )

    # 7. Random-graph scaling vs n in {6, 8, 10, 12} at beta = 0.8
    r6_rows: list[dict[str, object]] = []
    for n_val in (6, 8, 10, 12):
        block = data["r6_scaling_summary"][f"n_{n_val}"]["all"]
        ro = block["ratio"]["0.5"]
        rb = block["basis_ratio_0.5"]
        r6_rows.append({
            "n": n_val,
            "n_instances": int(block["n_instances"]),
            "exact_s_half_mean": f"{block['exact']['0.5']['mean']:.4f}",
            "ours_ratio_q25": f"{ro['q25']:.4f}",
            "ours_ratio_median": f"{ro['median']:.4f}",
            "ours_ratio_q75": f"{ro['q75']:.4f}",
            "basis_ratio_q25": f"{rb['q25']:.4f}",
            "basis_ratio_median": f"{rb['median']:.4f}",
            "basis_ratio_q75": f"{rb['q75']:.4f}",
        })
    write_csv(
        "r6_random_graph_scaling.csv",
        [
            "n", "n_instances", "exact_s_half_mean",
            "ours_ratio_q25", "ours_ratio_median", "ours_ratio_q75",
            "basis_ratio_q25", "basis_ratio_median", "basis_ratio_q75",
        ],
        r6_rows,
    )


if __name__ == "__main__":
    main()
