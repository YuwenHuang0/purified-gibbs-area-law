import PurifiedGibbs.Basic
import PurifiedGibbs.CrossNorms
import PurifiedGibbs.ProjectiveBounds
import PurifiedGibbs.SpectralBounds
import PurifiedGibbs.LocalAreaLaws
import PurifiedGibbs.ThresholdSharpness
import PurifiedGibbs.TermCountBounds

/-!
# PurifiedGibbs

Complete Lean 4 formalization of:
*"Rényi Entanglement Area Laws for Purified Gibbs States: Sharp Threshold and Upper Bounds"*
(C. H. M. Shiu and Y. Huang, ISIT 2027).

Modules:
- `PurifiedGibbs.Basic` — Hilbert–Schmidt & spectral operator norms, Boltzmann operators, Gibbs
  states, purified marginals, classical/quantum Rényi entropies, monotonicity, Klein's inequality.
- `PurifiedGibbs.CrossNorms` — Definition 2, Lemma 2(i)–(iii), Lemma 1.
- `PurifiedGibbs.ProjectiveBounds` — Hadamard three-lines alternating product inequality,
  Lemma 3, Theorem 1, Corollary 1, Remark 1.
- `PurifiedGibbs.SpectralBounds` — Lemma 4 (Petz affinity), Theorem 2, Proposition 1.
- `PurifiedGibbs.LocalAreaLaws` — LocalHamiltonian, Definition 1, Theorem 3, Corollary 2, Example 1.
- `PurifiedGibbs.ThresholdSharpness` — Theorem 4, Corollary 3, Proposition 3.
- `PurifiedGibbs.TermCountBounds` — Proposition 2 (commuting + high-temp bounded-degree).
-/
