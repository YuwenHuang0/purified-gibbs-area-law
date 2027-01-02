# Lean 4 Formal Verification Package: Purified Gibbs Area Laws

This directory contains a complete, self-contained **Lean 4 (`v4.15.0` + Mathlib `v4.15.0`)** formal verification suite covering all theoretical results across both manuscripts:

- **ISIT 2027 short conference paper:** IEEE ISIT 2027 submission (6 pages)
- **Extended manuscript PDF:** [paper/shiu_huang_isit2027_long.pdf](../paper/shiu_huang_isit2027_long.pdf) ([arXiv:2612.48681](https://arxiv.org/abs/2612.48681), 14 pages, Sections I to VIII and Appendices A to E)

## Quick Build and Verification

```bash
cd lean
lake exe cache get
lake build
lake env lean PurifiedGibbs/AxiomAudit.lean
```

Note on local memory: run at most one `lake build` or `lean` command at a time on a 16 GB machine.

## Module Overview (277 Theorems and Lemmas, 0 `sorry`, 0 Custom Axioms)

The Lean 4 development contains 277 machine-checked `theorem` and `lemma` declarations (255 public declarations and 22 `private` helpers) across 7 proof modules, with zero `sorry`, zero `admit`, zero `native_decide`, zero `by decide`, and zero custom axioms. `PurifiedGibbs/AxiomAudit.lean` runs `#print axioms` on all 255 public declarations and confirms that every proof depends strictly on Lean's standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`), or on no axioms at all for pure definitional and arithmetic lemmas.

| Lean Module | Total | Public | Private | Scope |
| :--- | ---: | ---: | ---: | :--- |
| `PurifiedGibbs/Basic.lean` | 101 | 99 | 2 | Matrix norms, Hermitian functional calculus, Gibbs states, purified states, and R\'enyi entropies |
| `PurifiedGibbs/CrossNorms.lean` | 41 | 41 | 0 | Projective cross norms (`projCrossNorm2`, `projCrossNormInf`), operator-Schmidt decomposition, Lemma 1, and Lemma 2 |
| `PurifiedGibbs/ProjectiveBounds.lean` | 33 | 30 | 3 | Imaginary-time evolution bound (`lem_proj_op`), Theorem 1 (`thm_entropic`, `thm_entropic_inf`), Corollary 1, and Remark 1 |
| `PurifiedGibbs/SpectralBounds.lean` | 36 | 26 | 10 | Petz affinity bound (`lem_affinity`), Theorem 2 (`thm_spectral`, `thm_spectral_inf`), and Proposition 1 (`prop_nondom`) |
| `PurifiedGibbs/LocalAreaLaws.lean` | 20 | 19 | 1 | Heterogeneous-dimension $k$-local Hamiltonians, `IsStrengthControlled`, Example 1 (`example_tfim`), Theorem 3, and Corollary 2 |
| `PurifiedGibbs/TermCountBounds.lean` | 24 | 18 | 6 | Commuting and high-temperature bounded-degree term-count bounds for $0 < \alpha < 1/2$ (`prop_term_count_commuting`, `prop_term_count_high_temp`) |
| `PurifiedGibbs/ThresholdSharpness.lean` | 22 | 22 | 0 | Weak-pair counterexample family (`thm_tight_item1/2/3`, `c_tight_bounds`), iff characterization (`cor_iff`, `cor_iff_inf`, `cor_iff_no_sublinear`), and Proposition 3 (`prop_spec_sharp`) |
| `PurifiedGibbs/AxiomAudit.lean` | N/A | 255 | N/A | `#print axioms` audit covering **all 255 public theorems and lemmas** |

## Formalization Scope and Boundary

To keep claims strictly aligned with what Lean checks end-to-end:

- **End-to-end machine-checked in Lean 4:**
  - Finite-dimensional Hermitian matrix functional calculus, Gibbs normalization, purified state bipartition entropies, and R\'enyi monotonicity endpoints.
  - Projective cross norms, operator-Schmidt R\'enyi entropy identity, and imaginary-time evolution upper bound across non-commuting local decompositions.
  - Petz affinity inequality, spectral-width optimization bound, and non-dominance witness between projective and spectral bounds.
  - Heterogeneous-dimension $k$-local Hamiltonian formalism (`LocalHamiltonian`), operator-norm strength-controlled area law (Theorem 3), and explicit basis bound (Corollary 2).
  - Weak-pair sharpness family at $\alpha = 1/2$ (including constant $c = \log(1 + \tanh^2(1/2)) \approx 0.194$), divergence for $0 < \alpha < 1/2$, and exact iff characterization (`cor_iff`, `cor_iff_inf`, `cor_iff_no_sublinear`).
  - Commuting term-count bound for all $\alpha \in (0, \infty]$ and $\beta \geq 0$ (`prop_term_count_commuting`) and high-temperature bounded-degree bound for all $0 < \alpha < 1/2$ (`prop_term_count_high_temp`) with exact uniform quantifier order ($\forall \alpha \in (0, 1/2),\ \exists g_\alpha,\ \forall n, m, d, k, \Delta, \boldsymbol{H}, L, J, \beta$) and explicit `Summable` convergence proofs.
  - Rank-one maximally entangled projector bound at $\alpha = \infty$ (`prop_spec_sharp`).
- **Proof-route and specialization notes:**
  - **Proposition 2(2) (`prop_term_count_high_temp`):** verifies the exact manuscript statement without extra hypotheses or dependence on system size. Rather than formalizing variable-dimension simplex Bochner integrals directly as in Appendix D of the paper (which uses the hockey-stick identity $M(Q, U) = 1 + \sum_{q=1}^Q (B d^{2\lfloor k/2\rfloor})^q \binom{U + 2q}{2q}$), the Lean proof expands $e^{-t \boldsymbol{H}} e^{t \boldsymbol{H}_0}$ via an algebraic Cauchy-product power series with integer binomial rank cap $M_{\mathrm{Lean}}(Q, U) = 1 + (Q + U + 1)(Q + 1)\max\{1, B d^{2\lfloor k/2\rfloor}\}^Q \binom{U + 3Q}{2Q}$. Both rank caps share the same $2\log(\log j) + O(1)$ leading asymptotic growth rate in the Cauchy root test.
  - **Proposition 3 (`prop_spec_sharp`):** constructs the standard maximally entangled state $|\Phi_N\rangle = 2^{-N/2} \sum_{j=0}^{2^N-1} |j\rangle_L |j\rangle_R$ and proves $1 - 1/N < S_\infty / [(\beta/2)\Delta_\lambda(\boldsymbol{H}_N)] \leq 1$ for all $N \geq 1$.

## Manuscript-to-Lean Correspondence Table

| Paper Result | Label | Lean 4 Module | Lean 4 Declaration(s) |
| :--- | :--- | :--- | :--- |
| Definition 1 (Strength-controlled area law) | `def:isit_area_law` | `PurifiedGibbs/LocalAreaLaws.lean` | `IsStrengthControlled`, `IsStrengthControlledInf` |
| Example 1 (Transverse-field Ising model) | `ex:isit_chain` | `PurifiedGibbs/LocalAreaLaws.lean` | `example_tfim` |
| Definition 2 (Projective cross norms) | `def:isit_cross_norms` | `PurifiedGibbs/CrossNorms.lean` | `projCrossNorm2`, `projCrossNormInf` |
| Lemma 1 (Operator-Schmidt entropy identity) | `lem:isit_schmidt_entropy` | `PurifiedGibbs/CrossNorms.lean` | `lem_schmidt_entropy`, `purifiedRenyi_eq_opSchmidtWeights` |
| Lemma 2 (Cross-norm properties) | `lem:isit_norms` | `PurifiedGibbs/CrossNorms.lean` | `projCrossNorm2_eq_sum_opSchmidtVals`, `opNorm_le_projCrossNormInf`, `projCrossNorm2_add_le`, `projCrossNormInf_add_le` |
| Lemma 3 (Imaginary-time operator bound) | `lem:isit_proj_op` | `PurifiedGibbs/ProjectiveBounds.lean` | `lem_proj_op` |
| Theorem 1 (Entropic projective-norm bound) | `thm:isit_entropic` | `PurifiedGibbs/ProjectiveBounds.lean` | `thm_entropic`, `thm_entropic_inf` |
| Corollary 1 (Variational upper bound) | `cor:isit_var` | `PurifiedGibbs/ProjectiveBounds.lean` | `cor_var`, `cor_var_inf` |
| Remark 1 (Projective versus operator norm) | `rem:isit_pi_vs_op` | `PurifiedGibbs/ProjectiveBounds.lean` | `rem_pi_vs_op` |
| Lemma 4 (Petz affinity bound) | `lem:isit_affinity` | `PurifiedGibbs/SpectralBounds.lean` | `lem_affinity` |
| Theorem 2 (Spectral-width bound) | `thm:isit_spectral` | `PurifiedGibbs/SpectralBounds.lean` | `thm_spectral`, `thm_spectral_inf` |
| Proposition 1 (Non-dominance of bounds) | `prop:isit_nondom` | `PurifiedGibbs/SpectralBounds.lean` | `prop_nondom` |
| Theorem 3 (Local Hamiltonian area law) | `thm:isit_local` | `PurifiedGibbs/LocalAreaLaws.lean` | `thm_local` |
| Corollary 2 (Explicit area-law bound) | `cor:isit_area` | `PurifiedGibbs/LocalAreaLaws.lean` | `cor_area` |
| Theorem 4 (Sharpness at threshold $\alpha = 1/2$) | `thm:isit_tight` | `PurifiedGibbs/ThresholdSharpness.lean` | `thm_tight_item1`, `thm_tight_item2`, `thm_tight_item3`, `c_tight_bounds` |
| Corollary 3 (Exact iff characterization) | `cor:isit_iff` | `PurifiedGibbs/ThresholdSharpness.lean` | `cor_iff`, `cor_iff_inf`, `cor_iff_no_sublinear` |
| Proposition 2 (Term-count bounds for $\alpha < 1/2$) | `prop:isit_term_count` | `PurifiedGibbs/TermCountBounds.lean` | `prop_term_count_commuting`, `prop_term_count_high_temp` |
| Proposition 3 (Sharpness at $\alpha = \infty$) | `prop:isit_spec_sharp` | `PurifiedGibbs/ThresholdSharpness.lean` | `prop_spec_sharp` |
