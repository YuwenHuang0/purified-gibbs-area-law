# Rényi Entanglement Area Laws for Purified Gibbs States: Sharp Threshold and Upper Bounds

![IEEE ISIT 2027](https://img.shields.io/badge/IEEE%20ISIT-2027-00629B.svg)
[![arXiv:2612.48681](https://img.shields.io/badge/arXiv-2612.48681-b31b1b.svg)](https://arxiv.org/abs/2612.48681)
[![Lean 4 & Data Verification](https://github.com/YuwenHuang0/purified-gibbs-area-law/actions/workflows/verify.yml/badge.svg)](https://github.com/YuwenHuang0/purified-gibbs-area-law/actions/workflows/verify.yml)
![Lean 4 v4.15.0](https://img.shields.io/badge/Lean%204-v4.15.0-purple.svg)
![Theorems: 277 verified](https://img.shields.io/badge/Lean%204-277%20theorems%20(0%20sorry)-brightgreen.svg)
![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B-3776AB.svg)
![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)

Official simulation code, strict RFC 8259 benchmark dataset (`results/benchmark_v2.json` and 7 tidy CSV exports in `results/csv/`), native IEEE TikZ/PGFPlots figure sources (`figures/`), an automated verification suite (`scripts/verify_results.py` and `tests/test_verification.py`), and a **Lean 4 formal verification package** (`lean/`). The Lean 4 development contains 277 machine-checked `theorem` and `lemma` declarations (255 public declarations audited in `AxiomAudit.lean` and 22 `private` helpers) covering every theoretical statement in the paper with zero `sorry` declarations and zero custom axioms, accompanying:

> **Rényi Entanglement Area Laws for Purified Gibbs States: Sharp Threshold and Upper Bounds**  
> Chun Hei Michael Shiu and Yuwen Huang  
> Submitted to *IEEE International Symposium on Information Theory (ISIT 2027)*  
> arXiv preprint: [arXiv:2612.48681](https://arxiv.org/abs/2612.48681)  
> Extended manuscript PDF: [paper/shiu_huang_isit2027_long.pdf](paper/shiu_huang_isit2027_long.pdf) (14 pages, Sections I to VIII and Appendices A to E)

## Highlights

- **Lean 4 formalization (277 theorems and lemmas, 100% public axiom audit)**: The Lean 4 development (`lean/`, pinned to `leanprover/lean4:v4.15.0` and Mathlib `v4.15.0`) verifies all 18 numbered theoretical statements across 7 proof modules with zero `sorry`, zero `admit`, zero `native_decide`, zero `by decide`, and zero custom axioms. `AxiomAudit.lean` checks all 255 public declarations against `{propext, Classical.choice, Quot.sound}`. See [lean/README.md](lean/README.md) for the exact scope, module counts, and proof-route notes (including Proposition 2(2)'s algebraic Cauchy-product power-series expansion versus Appendix D's simplex integral).
- **Sharp threshold at $\alpha = 1/2$ and exact iff characterization**: Proves the projective-norm entropic bound (`thm_entropic`, `thm_entropic_inf`), the heterogeneous-dimension $k$-local area law (`thm_local`, `cor_area`), and the weak-pair counterexample family (`thm_tight_item1/2/3`, `c_tight_bounds` with $c = \log(1 + \tanh^2(1/2)) \approx 0.194$). Together these establish the exact equivalence `IsStrengthControlled α ↔ 1 / 2 ≤ α` (`cor_iff`, `cor_iff_inf`, `cor_iff_no_sublinear`).
- **Complementary regimes ($\alpha < 1/2$ term-count bounds and $\alpha = \infty$ spectral sharpness)**: Establishes that bounding the number of crossing terms restores area laws for $0 < \alpha < 1/2$ in commuting systems (`prop_term_count_commuting`) and high-temperature bounded-degree systems (`prop_term_count_high_temp`, with uniform quantifier order and explicit `Summable` proofs). For $\alpha > 1$, establishes the spectral-width bound (`thm_spectral`, `thm_spectral_inf`), non-dominance (`prop_nondom`), and asymptotic sharpness of the prefactor $1/2$ at $\alpha = \infty$ (`prop_spec_sharp`).
- **Multi-topology and 64-qubit MPO benchmarks (`results/benchmark_v2.json`, `results/csv/`)**: Evaluates ten $n = 12$ physical models at $\beta \in \{0.8, 1.0, 1.5\}$, 500 random graphs across five topologies at $n = 10$ (0 bound violations, median ratio $1.8155\times$ versus basis bound $11.0599\times$), scaling across $n \in \{6, 8, 10, 12\}$, temperature sweeps, $\alpha$-order crossover, and 4th-order Suzuki-Trotter MPO purification up to $n = 64$ on four 1D chains and $n = 24$ on the 2D Heisenberg ladder (cross-checked against exact diagonalization for $n \leq 12$). All inapplicable fields (such as `ours_spec` at $\alpha \leq 1$) are stored strictly as RFC 8259 JSON `null` rather than `NaN`.

## Repository Structure

```text
.
├── lean/                                   # Standalone Lean 4 + Mathlib formal verification package
│   ├── lean-toolchain                      # leanprover/lean4:v4.15.0
│   ├── lakefile.lean                       # Lake build configuration
│   ├── lake-manifest.json                  # Pinned Mathlib dependency manifest
│   ├── README.md                           # Statement mapping, counts, and proof-route notes
│   ├── PurifiedGibbs.lean                  # Root module import
│   └── PurifiedGibbs/                      # 7 proof modules (277 declarations) + AxiomAudit.lean
│       ├── Basic.lean                      # 101 (99 pub, 2 priv): norms, Gibbs, Rényi entropy
│       ├── CrossNorms.lean                 #  41 (41 pub, 0 priv): cross norms, Lemmas 1 and 2
│       ├── ProjectiveBounds.lean           #  33 (30 pub, 3 priv): Lemma 3, Thm. 1, Cor. 1, Rem. 1
│       ├── SpectralBounds.lean             #  36 (26 pub, 10 priv): Lemma 4, Thm. 2, Prop. 1
│       ├── LocalAreaLaws.lean              #  20 (19 pub, 1 priv): Def. 1, Ex. 1, Thm. 3, Cor. 2
│       ├── TermCountBounds.lean            #  24 (18 pub, 6 priv): Prop. 2(1) and Prop. 2(2)
│       ├── ThresholdSharpness.lean         #  22 (22 pub, 0 priv): Thm. 4, Cor. 3, Prop. 3
│       └── AxiomAudit.lean                 # #print axioms audit (all 255 public declarations)
├── scripts/
│   ├── hpc4_benchmark.py                   # Exact diagonalization, projective & spectral bounds
│   ├── mpo_purification.py                 # 4th-order Suzuki-Trotter MPO purification (up to n = 64)
│   ├── rerun_v2.py                         # Full benchmark runner (non-destructive results/repro/)
│   ├── run_mpo_only.py                     # Standalone MPO scaling runner (non-destructive)
│   ├── export_csv_tables.py                # Exports 7 tidy CSV tables from benchmark_v2.json
│   ├── export_pgf_data.py                  # Exports 17 LF-clean PGFPlots data files
│   └── verify_results.py                   # End-to-end JSON, table, live ED, CSV & Lean verifier
├── results/
│   ├── benchmark_v2.json                   # Strict RFC 8259 archived benchmark dataset
│   └── csv/                                # 7 tidy CSV tables matching paper tables and analyses
│       ├── table3_main_n12_beta0p8.csv
│       ├── table5_ablation_n12_beta1p0.csv
│       ├── table6_supp_n12_beta1p5.csv
│       ├── table6_mpo_scaling_summary.csv
│       ├── table6_prop3_sharpness.csv
│       ├── exp5_random_graphs_summary.csv
│       └── r6_random_graph_scaling.csv
├── paper/
│   └── shiu_huang_isit2027_long.pdf        # Complete 14-page extended manuscript (Appendices A to E)
├── figures/
│   ├── tikz/                               # Native TikZ/PGFPlots sources (Figs. 1 to 5)
│   └── data/                               # 17 exported CSV/TeX plot files (Figs. 2 to 5)
├── tests/
│   └── test_verification.py                # Pytest regression suite (run in GitHub Actions CI)
├── .github/workflows/verify.yml            # Automated Pytest, parity & Lean 4 axiom CI
├── .gitattributes                          # Enforces LF line endings and binary PDFs
├── CITATION.cff                            # Machine-readable citation metadata
├── requirements.txt
├── LICENSE                                 # MIT License
└── .gitignore
```

## Key Benchmark Summary (`results/csv/`)

### Main $n = 12$ Benchmarks at $\beta = 0.8$ (Table III, `results/csv/table3_main_n12_beta0p8.csv`)

| Model ($n = 12$, $\beta = 0.8$) | Exact $S_{1/2}$ | Basis (Cor. 2) | **Ours ($S_{1/2}$)** | **Median Ratio** | Exact $S_\infty$ | Wolf MI | **Ours ($S_\infty$)** |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 1D Critical TFIM | 0.4803 | 4.000 | **0.5795** | **1.207** | 0.0954 | 1.600 | **0.5795** |
| 1D Chaotic XYZ+Field | 1.0623 | 9.200 | **1.4167** | **1.334** | 0.2076 | 3.680 | **1.4167** |
| 2D Heisenberg Ladder ($2 \times 6$) | 1.7094 | 14.400 | **2.3215** | **1.358** | 0.2435 | 5.760 | **1.9200** |
| 2D Heisenberg Grid ($3 \times 4$) | 2.4761 | 21.600 | **3.5105** | **1.418** | 0.3446 | 8.640 | **2.8800** |
| 1D Rydberg Array | 0.2469 | 2.000 | **0.3727** | **1.509** | 0.0186 | 0.800 | **0.3727** |
| 3-Local Cluster-Ising | 0.8754 | 7.800 | **0.9213** | **1.052** | 0.1800 | 2.621 | **0.9213** |
| 1D Long-Range Dipolar ($1/r^3$) | 0.5835 | 6.083 | **0.8658** | **1.484** | 0.1500 | 2.433 | **0.8658** |
| Disordered Heisenberg (30 samples) | 0.6986 | 6.400 | **1.0634** | **1.484** | 0.0728 | 2.560 | **0.8741** |
| Weighted Tree (30 samples) | 0.4676 | 3.955 | **0.6693** | **1.408** | 0.0418 | 1.582 | **0.6396** |
| Random 3-Regular (30 samples) | 1.8516 | 17.057 | **2.8320** | **1.549** | 0.2043 | 5.883 | **2.6524** |

### Random-Graph Ensemble at $n = 10$ (500 Instances, `results/csv/exp5_random_graphs_summary.csv`)

| Topology | Instances | Mean Exact $S_{1/2}$ | Mean Ours ($S_{1/2}$) | Median Ours Ratio | Median Basis Ratio | Ours $>$ Volume | Basis $>$ Volume |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 1D Chain | 100 | 0.5322 | 0.9459 | 1.6241 | 9.7142 | 0 / 100 | 34 / 100 |
| 2D Grid | 100 | 0.9948 | 1.8211 | 1.5608 | 9.3128 | 0 / 100 | 79 / 100 |
| Tree | 100 | 0.5114 | 0.9122 | 1.5698 | 9.3501 | 0 / 100 | 30 / 100 |
| Random 3-Regular | 100 | 1.7762 | 3.8338 | 1.9776 | 11.4781 | 10 / 100 | 93 / 100 |
| Erdos-Renyi | 100 | 2.3066 | 6.8962 | 2.6673 | 16.0227 | 44 / 100 | 100 / 100 |
| **All 500 Random Graphs** | **500** | **1.2242** | **2.8818** | **1.8155** | **11.0599** | **54 / 500** | **336 / 500** |

### 4th-Order Suzuki-Trotter MPO Scaling at $\beta = 1.0$ (`results/csv/table6_mpo_scaling_summary.csv`)

| Model ($\beta = 1.0$) | Range of $n$ | $S_{1/2}(n_{\max})$ | $C_\beta(n_{\max})$ | $Z$-Free ($n_{\max}$) | $\chi_{\mathrm{b}}$ | Time (s) | Max ED $\lvert \Delta S_{1/2} \rvert$ ($n \leq 12$) | Max ED $\lvert \Delta C_\beta \rvert$ ($n \leq 12$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 1D Critical TFIM | 4 to 64 | 0.5359 | 0.6985 | 1.0000 | 13 | 3.08 | `1.01e-07` | `3.40e-08` |
| 1D Chaotic XYZ+Field | 4 to 64 | 1.1713 | 1.7395 | 2.3578 | 96 | 123.27 | `1.30e-06` | `4.81e-07` |
| 1D Rydberg Array | 6 to 64 | 0.2868 | 0.4631 | 0.5245 | 15 | 14.17 | `1.18e-07` | `3.62e-09` |
| 3-Local Cluster-Ising | 6 to 64 | 0.9877 | 1.0674 | 1.6378 | 45 | 104.88 | `3.12e-07` | `3.07e-09` |
| 2D Heisenberg Ladder | 4 to 24 | 1.8414 | 2.8469 | 3.6020 | 128 | 528.65 | `2.68e-03` | `1.24e-05` |

## Paper-to-Lean-4 and Test Verification Matrix

| Paper Result (ISIT 2027 / Extended) | Lean 4 Module & Key Declarations | Formalized Scope | Python / CSV / Figure Artifact |
| :--- | :--- | :--- | :--- |
| Def. 1 & Ex. 1 (Area-law definition, TFIM) | `LocalAreaLaws.lean`: `IsStrengthControlled`, `IsStrengthControlledInf`, `example_tfim` | Formal area-law predicate and TFIM check | `figures/tikz/fig1_mechanism.tex` |
| Def. 2, Lem. 1 & Lem. 2 (Cross norms & Schmidt entropy) | `CrossNorms.lean`: `projCrossNorm2`, `projCrossNormInf`, `lem_schmidt_entropy`, `opNorm_le_projCrossNormInf` | Complete finite-dimensional matrix proof | `scripts/verify_results.py` |
| Lem. 3, Thm. 1, Cor. 1 & Rem. 1 (Projective-norm bounds) | `ProjectiveBounds.lean`: `lem_proj_op`, `thm_entropic`, `thm_entropic_inf`, `cor_var`, `cor_var_inf`, `rem_pi_vs_op` | Complete proof for all $\alpha \geq 1/2$ and $\beta \geq 0$ | `results/csv/table3_main_n12_beta0p8.csv`, `table5_ablation_n12_beta1p0.csv` |
| Lem. 4, Thm. 2 & Prop. 1 (Spectral-width bound & non-dominance) | `SpectralBounds.lean`: `lem_affinity`, `thm_spectral`, `thm_spectral_inf`, `prop_nondom` | Complete proof for $\alpha > 1$ and witness | `figures/tikz/fig2_bounds.tex`, `figures/data/fig2_ab.csv` |
| Thm. 3 & Cor. 2 (Local Hamiltonian area law) | `LocalAreaLaws.lean`: `thm_local`, `cor_area` | Heterogeneous-dimension $k$-local proof | `results/csv/exp5_random_graphs_summary.csv`, `r6_random_graph_scaling.csv` |
| Thm. 4 & Cor. 3 (Threshold sharpness & exact iff) | `ThresholdSharpness.lean`: `thm_tight_item1/2/3`, `c_tight_bounds`, `cor_iff`, `cor_iff_inf`, `cor_iff_no_sublinear` | Complete sharpness proof and $c \approx 0.194$ | `figures/data/fig2_c.csv`, `fig2_c_markers.csv`, `scripts/verify_results.py` |
| Prop. 2(1) & Prop. 2(2) (Term-count bounds for $\alpha < 1/2$) | `TermCountBounds.lean`: `prop_term_count_commuting`, `prop_term_count_high_temp` | Exact uniform statement (`Summable` proved, Cauchy-product route) | [lean/README.md](lean/README.md) |
| Prop. 3 (Asymptotic sharpness at $\alpha = \infty$) | `ThresholdSharpness.lean`: `prop_spec_sharp` | Standard maximally entangled projector squeeze | `results/csv/table6_prop3_sharpness.csv` |
| Figs. 3 to 5 & Table VI (Scaling, sweeps & MPO validation) | N/A (numerical experiments) | Exact ED ($n \leq 12$) and 4th-order MPO ($n \leq 64$) | `figures/tikz/fig3_exp_main.tex`, `fig4_ensemble.tex`, `fig5_sweeps.tex`, `table6_*.csv` |

See [lean/README.md](lean/README.md) for the complete row-by-row theorem mapping and proof-route notes.

## Quick Verification

### 1. Verify Archived Data, CSV/PGF Exports, Live Hamiltonians, and Lean Hygiene

```bash
pip install -r requirements.txt
pytest -q
python scripts/verify_results.py
python scripts/export_csv_tables.py
python scripts/export_pgf_data.py
```

Tested with Python 3.12.10, NumPy 2.4.6, and SciPy 1.17.1. Optionally install PyTorch (`pip install torch`) for roughly 6 times faster multi-threaded MKL exact diagonalization at $n = 12$.

### 2. Rebuild Lean 4 Proofs and Verify Axioms

```bash
cd lean
lake exe cache get
lake build
lake env lean PurifiedGibbs/AxiomAudit.lean
```

### 3. Full Benchmark and MPO Reproduction (Non-Destructive)

Both simulation scripts default to `results/repro/` so they never overwrite the archived `results/benchmark_v2.json`. Pass `--compare-canonical` to verify global metrics against the published archive:

```bash
python scripts/rerun_v2.py --out-dir results/repro --compare-canonical
python scripts/run_mpo_only.py --out-dir results/repro
```

Note on recorded runtimes: inside `results/benchmark_v2.json`, `meta.aggregation_elapsed_s` records the final checkpoint-merge assembly time (`0.42 s`), whereas `meta.sum_recorded_instance_elapsed_s` records the cumulative per-instance compute time (`6835.26 s`). Individual wall-clock runtimes are stored in each record's `t_eigh_s`, `t_bnd_s`, `elapsed_s`, and `elapsed_total_s` fields.

## Citation

```bibtex
@misc{ShiuHuang2026Long,
  title         = {R\'enyi Entanglement Area Laws for Purified {G}ibbs States: Sharp Threshold and Upper Bounds (Extended Version)},
  author        = {Shiu, Chun Hei Michael and Huang, Yuwen},
  year          = {2026},
  eprint        = {2612.48681},
  archivePrefix = {arXiv},
  primaryClass  = {quant-ph},
  url           = {https://github.com/YuwenHuang0/purified-gibbs-area-law/blob/main/paper/shiu_huang_isit2027_long.pdf}
}
```

## License

This project is released under the [MIT License](LICENSE).
