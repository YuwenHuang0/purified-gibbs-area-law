"""Export exact numeric data from results/benchmark_v2.json to CSV for native TikZ/pgfplots figures."""

from __future__ import annotations

import csv
import json
from pathlib import Path

import numpy as np


def _boxplot_stats_1p5(vals: list[float]) -> dict[str, object]:
    arr = np.asarray(vals, dtype=float)
    q1, med, q3 = np.percentile(arr, [25.0, 50.0, 75.0])
    iqr = q3 - q1
    lo_fence = q1 - 1.5 * iqr
    hi_fence = q3 + 1.5 * iqr
    non_out = arr[(arr >= lo_fence) & (arr <= hi_fence)]
    whislo = float(np.min(non_out)) if non_out.size else float(q1)
    whishi = float(np.max(non_out)) if non_out.size else float(q3)
    fliers = [float(x) for x in arr if x < whislo or x > whishi]
    return {"whislo": whislo, "q1": float(q1), "med": float(med), "q3": float(q3), "whishi": whishi, "fliers": fliers}


def entropy_h_n(n_vals: np.ndarray, alpha: float, beta_eta: float) -> np.ndarray:
    x = beta_eta / (2.0 * n_vals)
    p_plus = np.cosh(x) ** 2 / np.cosh(2.0 * x)
    p_minus = np.sinh(x) ** 2 / np.cosh(2.0 * x)
    if np.isclose(alpha, 1.0):
        term_plus = p_plus * np.log(p_plus)
        term_minus = np.where(p_minus > 0, p_minus * np.log(p_minus), 0.0)
        return -n_vals * (term_plus + term_minus)
    return (n_vals / (1.0 - alpha)) * np.log(p_plus ** alpha + p_minus ** alpha)


def exact_s_inf_swap(beta_eta_vals: np.ndarray) -> np.ndarray:
    i2 = np.eye(2, dtype=float)
    px = np.array([[0.0, 1.0], [1.0, 0.0]])
    py = np.array([[0.0, -1.0j], [1.0j, 0.0]])
    pz = np.array([[1.0, 0.0], [0.0, -1.0]])
    swap2 = 0.5 * (np.kron(i2, i2) + np.kron(px, px) + np.kron(py, py) + np.kron(pz, pz))
    i4 = np.eye(4, dtype=complex)
    out = np.zeros_like(beta_eta_vals, dtype=float)
    for idx, be in enumerate(beta_eta_vals):
        op = np.cosh(be / 2.0) * i4 + np.sinh(be / 2.0) * swap2
        mat = op.reshape(2, 2, 2, 2).transpose(0, 2, 1, 3).reshape(4, 4)
        s = np.linalg.svd(mat, compute_uv=False)
        p1 = (s[0] ** 2) / np.sum(s ** 2)
        out[idx] = -np.log(p1)
    return out


def main() -> None:
    base_dir = Path(__file__).resolve().parent.parent
    data_dir = base_dir / "figures" / "data"
    data_dir.mkdir(parents=True, exist_ok=True)
    bench = json.loads((base_dir / "results" / "benchmark_v2.json").read_text(encoding="utf-8"))

    # 1. fig2_ab.csv (analytic + exact ED two-qubit comparisons)
    be_vals = np.linspace(0.0, 3.0, 200)
    spec_bound = be_vals
    c_beta_xx = np.where(be_vals > 0, be_vals - np.log(np.cosh(be_vals)), 0.0)
    c_beta_swap = np.where(
        be_vals > 0,
        2.0 * be_vals - np.log(np.cosh(be_vals) + 0.5 * np.sinh(be_vals)),
        0.0,
    )
    s_inf_xx = -np.log(np.cosh(be_vals / 2.0) ** 2 / np.cosh(be_vals))
    s_inf_swap = exact_s_inf_swap(be_vals)
    with (data_dir / "fig2_ab.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["be", "spec", "cbeta_xx", "cbeta_swap", "sinf_xx", "sinf_swap"])
        for row in zip(be_vals, spec_bound, c_beta_xx, c_beta_swap, s_inf_xx, s_inf_swap):
            w.writerow([f"{v:.6f}" for v in row])

    # 2. fig2_c.csv & fig2_c_markers.csv
    beta_eta = 2.0
    n_vals = np.arange(1, 151)
    with (data_dir / "fig2_c.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["N", "a025", "a035", "a050", "a100"])
        for n, v1, v2, v3, v4 in zip(
            n_vals,
            entropy_h_n(n_vals, 0.25, beta_eta),
            entropy_h_n(n_vals, 0.35, beta_eta),
            entropy_h_n(n_vals, 0.50, beta_eta),
            entropy_h_n(n_vals, 1.00, beta_eta),
        ):
            w.writerow([int(n), f"{v1:.6f}", f"{v2:.6f}", f"{v3:.6f}", f"{v4:.6f}"])

    n_markers = np.array([1, 15, 35, 60, 85, 110, 138])
    with (data_dir / "fig2_c_markers.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["N", "cbeta"])
        for n, v in zip(n_markers, beta_eta - n_markers * np.log(np.cosh(beta_eta / n_markers))):
            w.writerow([int(n), f"{v:.6f}"])

    # 3. fig3_a_mpo.csv: Large-n MPO scaling at beta = 1.0 (TFIM, XYZ_Field, Rydberg, Cluster_3Local up to n=64; Ladder_2D up to n=24)
    mpo = [r for r in bench["mpo_scaling"] if abs(r["beta"] - 1.0) < 1e-12]
    for model, fn in (
        ("TFIM", "fig3_a_tfim.csv"),
        ("XYZ_Field", "fig3_a_xyz.csv"),
        ("Rydberg", "fig3_a_ryd.csv"),
        ("Cluster_3Local", "fig3_a_cluster.csv"),
        ("Ladder_2D", "fig3_a_ladder.csv"),
    ):
        sub = sorted([r for r in mpo if r["model"] == model], key=lambda x: x["n"])
        with (data_dir / fn).open("w", newline="", encoding="utf-8") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(["n", "exact", "cbeta", "zfree", "basis", "vol"])
            for r in sub:
                w.writerow([
                    int(r["n"]),
                    f"{r['exact']['0.5']:.6f}",
                    f"{r['C_beta']:.6f}",
                    f"{r['B_zfree']:.6f}",
                    f"{r['B_basis_tr']:.6f}",
                    f"{r['B_vol']:.6f}",
                ])

    # 4. fig3_b_temp.csv: n=10 temperature sweep beta in [0.05, 5.0] (Bound / Exact ratio at S_1/2 and exact S_1/2)
    t10 = bench["temp_n10_summary"]
    betas = [row["beta"] for row in t10["TFIM"]]
    with (data_dir / "fig3_b_temp.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")
        cols = ["beta"]
        models_t = ["TFIM", "XYZ_Field", "Ladder_2D", "Rydberg", "Cluster_3Local", "Dipolar_1r3", "MBL_Heisenberg", "Tree", "3Reg_Expander"]
        for m in models_t:
            cols.extend([f"{m}_ratio", f"{m}_ours", f"{m}_exact", f"{m}_wolf_ratio"])
        w.writerow(cols)
        for i, b in enumerate(betas):
            row = [f"{b:.6f}"]
            for m in models_t:
                e = t10[m][i]
                ex_inf = e["exact"]["inf"]["mean"]
                wolf_r = e["B_wolf_op"]["mean"] / ex_inf if ex_inf > 1e-12 else 0.0
                row.extend([
                    f"{e['ratio']['0.5']['median']:.6f}",
                    f"{e['ours_best']['0.5']['mean']:.6f}",
                    f"{e['exact']['0.5']['mean']:.6f}",
                    f"{wolf_r:.6f}",
                ])
            w.writerow(row)

    # 5. fig3_c.csv (500 random graphs, unified std=0.45, fair traceless Basis Bound)
    recs = bench["exp5_raw"]
    with (data_dir / "fig3_c.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["exact", "ours", "basis", "vol"])
        for r in recs:
            w.writerow([
                f"{r['exact']['0.5']:.6f}",
                f"{r['ours_best']['0.5']:.6f}",
                f"{r['B_basis']:.6f}",
                f"{r['B_vol']:.6f}",
            ])

    # 6. fig4_b_box.csv + fig4_b_fliers.csv (box statistics WITH outlier fliers!)
    topo_order = [
        ("1D_Chain", "1D Chain"),
        ("2D_Grid", "2D Grid"),
        ("Tree", "Tree"),
        ("3Reg_Expander", "3-Regular"),
        ("Erdos_Renyi", "Erdos-Renyi"),
    ]
    with (data_dir / "fig4_b_box.csv").open("w", newline="", encoding="utf-8") as f_box, \
         (data_dir / "fig4_b_fliers.csv").open("w", newline="", encoding="utf-8") as f_fl:
        wb = csv.writer(f_box, lineterminator="\n")
        wf = csv.writer(f_fl, lineterminator="\n")
        wb.writerow(["topo_idx", "method", "lw", "q1", "med", "q3", "uw", "maxv"])
        wf.writerow(["x", "y", "method"])
        for idx, (key, _) in enumerate(topo_order):
            sub = [r for r in recs if r["params"]["model"] == key]
            r_our = [r["ours_best"]["0.5"] / r["exact"]["0.5"] for r in sub]
            r_bas = [r["B_basis"] / r["exact"]["0.5"] for r in sub]
            for method, arr, offset in (("ours", r_our, -0.16), ("basis", r_bas, +0.16)):
                st = _boxplot_stats_1p5(arr)
                wb.writerow([
                    idx, method,
                    f"{st['whislo']:.6f}", f"{st['q1']:.6f}", f"{st['med']:.6f}",
                    f"{st['q3']:.6f}", f"{st['whishi']:.6f}", f"{max(arr):.6f}",
                ])
                for fl in st["fliers"]:
                    wf.writerow([f"{idx + offset:.3f}", f"{fl:.6f}", method])

    # 7. fig4_c_r6.csv: Random-graph scaling vs n in {6, 8, 10, 12} at fixed beta = 0.8 (exact raw percentiles!)
    r6 = bench["r6_scaling_summary"]
    with (data_dir / "fig4_c_r6.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["n", "ours_med", "ours_q25", "ours_q75", "basis_med", "basis_q25", "basis_q75"])
        for n_val in (6, 8, 10, 12):
            a = r6[f"n_{n_val}"]["all"]["ratio"]["0.5"]
            br = r6[f"n_{n_val}"]["all"]["basis_ratio_0.5"]
            w.writerow([
                n_val,
                f"{a['median']:.6f}", f"{a['q25']:.6f}", f"{a['q75']:.6f}",
                f"{br['median']:.6f}", f"{br['q25']:.6f}", f"{br['q75']:.6f}",
            ])

    # 8. fig5_a_alpha.csv (alpha-crossover for Isotropic Ladder, XYZ, Rydberg at n=12, beta=1.5)
    alpha_sw = bench["alpha_sweep"]
    iso = next(s for s in alpha_sw if s["model"] == "Isotropic_Ladder")
    pairs = sorted((float(ak), iso["exact_by_alpha"][ak]) for ak in iso["alphas"] if ak != "inf")
    c_beta = float(iso["C_beta_opt"])
    half_dl = 0.5 * float(iso["beta"]) * float(iso["delta_lambda_opt"])
    a_star = c_beta / (c_beta - half_dl)
    eg = bench["exp5_global"]
    with (data_dir / "fig3_b_exact.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["alpha", "exact"])
        for a, ex in pairs:
            w.writerow([f"{a:.6f}", f"{ex:.6f}"])
    with (data_dir / "fig3_b_spec.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["alpha", "spec"])
        for a, _ in pairs:
            if a >= 1.65:
                w.writerow([f"{a:.6f}", f"{half_dl * (a / (a - 1.0)):.6f}"])
    (data_dir / "fig3_b_params.tex").write_text(
        f"\\def\\FigCbeta{{{c_beta:.4f}}}\n"
        f"\\def\\FigHalfDl{{{half_dl:.4f}}}\n"
        f"\\def\\FigAstar{{{a_star:.4f}}}\n"
        f"\\def\\FigThreeCMedian{{Median: ${eg['median_ratio_0.5']:.2f}{{\\times}}$ versus Basis ${eg['median_basis_ratio_0.5']:.2f}{{\\times}}$}}\n",
        encoding="utf-8",
    )

    # 9. fig5_c_bars.csv (n=12, beta=0.8: Tree(30), MBL(30), Ladder, Grid 3x4, 3-Reg(30), Dipolar 1/r^3)
    e08 = bench["exp1_summary"]["beta_0.8"]
    ens_models = [
        ("Tree", "Tree (30)"),
        ("MBL_Heisenberg", "Disord. (30)"),
        ("Ladder_2D", "Ladder"),
        ("Grid_3x4", "3x4 Grid"),
        ("3Reg_Expander", "3-Reg (30)"),
    ]
    with (data_dir / "fig5_c_bars.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["idx", "label", "ex_m", "ex_s", "our_m", "our_s", "zf_m", "zf_s", "bas_m", "bas_s"])
        for idx, (k, lbl) in enumerate(ens_models):
            e = e08[k]
            w.writerow([
                idx, lbl,
                f"{e['exact']['0.5']['mean']:.6f}", f"{e['exact']['0.5']['std']:.6f}",
                f"{e['ours_best']['0.5']['mean']:.6f}", f"{e['ours_best']['0.5']['std']:.6f}",
                f"{e['B_cor1_zfree']['mean']:.6f}", f"{e['B_cor1_zfree']['std']:.6f}",
                f"{e['B_basis']['mean']:.6f}", f"{e['B_basis']['std']:.6f}",
            ])

    eg = bench["exp5_global"]
    print(f"Exported figure CSVs to {data_dir}")
    print(f"Exp5 global: med_ours={eg['median_ratio_0.5']:.4f}, med_basis={eg['median_basis_ratio_0.5']:.4f}, ours>vol={eg['n_ours_gt_vol']}/500, basis>vol={eg['n_basis_gt_vol']}/500, min_margin={eg['min_margin']:.4f}")
    print(f"Isotropic Ladder: C_beta={c_beta:.4f}, half_dl={half_dl:.4f}, alpha*={a_star:.4f}")
    print(f"MPO max err: S_1/2={bench['meta']['mpo_max_err_S_0.5']:.2e}, C_beta={bench['meta']['mpo_max_err_C_beta']:.2e}, Z-free={bench['meta']['mpo_max_err_B_zfree']:.2e}")


if __name__ == "__main__":
    main()
