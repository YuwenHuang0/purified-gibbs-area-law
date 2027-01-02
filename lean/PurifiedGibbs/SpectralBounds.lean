import PurifiedGibbs.ProjectiveBounds

/-!
# PurifiedGibbs.SpectralBounds

Formalizes:
- **Lemma 4** (`lem_affinity`, `lem:isit_affinity`):
  Petz quantum affinity bound `-2 · log Tr(√τ √ω) ≤ min { D(τ ‖ ω), D(ω ‖ τ) }`.
- Extremal eigenvalues `maxEig`, `minEig`, `spectralWidth`, and crossing spectral width
  `deltaLambda H` (`Δ_λ(H; L | R)`, Eq. (5)).
- **Theorem 2** (`thm_spectral`, `thm:isit_spectral`):
  - `S_∞(Ψ_β; L L̄) ≤ (β / 2) · Δ_λ(H; L | R)`
  - `S_α(Ψ_β; L L̄) ≤ (α · β / (2 · (α - 1))) · Δ_λ(H; L | R)` for all `1 < α < ∞`
  - Norm-only dominance comparison against Corollary 1 for `α ≥ 2`.
- Pauli matrices `pauliX`, `pauliY`, `pauliZ` and **Proposition 1** (`prop_nondom`, `prop:isit_nondom`):
  Two-qubit non-dominance between `C_β` and `(α · β / (2 · (α - 1))) · Δ_λ` for `α > 3`.
-/

open scoped BigOperators Matrix Kronecker ComplexOrder
open Matrix Complex Filter Topology
set_option linter.unusedSectionVars false

namespace PurifiedGibbs

/-! ### 1. Lemma 4: Quantum Affinity Bound (Petz 1986) -/

section Affinity

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma trace_diagonal_mul_conj_re {m : Type*} [Fintype m] [DecidableEq m]
    (d1 d2 : m → ℝ) (W : Matrix m m ℂ) :
    (Matrix.diagonal (fun i => (d1 i : ℂ)) *
      (W * Matrix.diagonal (fun j => (d2 j : ℂ)) * Wᴴ)).trace.re =
    ∑ i : m, ∑ j : m, Complex.normSq (W i j) * (d1 i * d2 j) := by
  have hmul : ∀ i : m, (W * Matrix.diagonal (fun j => (d2 j : ℂ)) * Wᴴ) i i =
      ∑ j : m, W i j * (d2 j : ℂ) * star (W i j) := fun i => by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, hmul, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hw : W i j * star (W i j) = (Complex.normSq (W i j) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  have h1 : (d1 i : ℂ) * (W i j * (d2 j : ℂ) * star (W i j)) =
      ((Complex.normSq (W i j) * (d1 i * d2 j) : ℝ) : ℂ) := by
    calc (d1 i : ℂ) * (W i j * (d2 j : ℂ) * star (W i j))
        = (W i j * star (W i j)) * ((d1 i : ℂ) * (d2 j : ℂ)) := by ring
      _ = ((Complex.normSq (W i j) * (d1 i * d2 j) : ℝ) : ℂ) := by rw [hw]; push_cast; ring
  rw [h1, Complex.ofReal_re]

/-- **Lemma 4** (`lem:isit_affinity`, `lem_affinity`):
    For positive-definite density operators `τ, ω`,
    `-2 · log Re Tr(√τ √ω) ≤ min { D(τ ‖ ω), D(ω ‖ τ) }`. -/
theorem lem_affinity [Nonempty m]
    {τ ω : Matrix m m ℂ} (hτ : τ.PosDef) (hω : ω.PosDef)
    (hτ_tr : τ.trace = 1) (hω_tr : ω.trace = 1) :
    -2 * Real.log ((hermFunc hτ.1 Real.sqrt * hermFunc hω.1 Real.sqrt).trace.re) ≤
      min (quantumRelEntropy hτ.1 hω.1) (quantumRelEntropy hω.1 hτ.1) := by
  -- One-sided bound via Jensen's inequality on `Real.log` (`strictConcaveOn_log_Ioi.concaveOn`).
  have hone : ∀ {ρ σ : Matrix m m ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef),
      ρ.trace = 1 → σ.trace = 1 →
      -2 * Real.log ((hermFunc hρ.1 Real.sqrt * hermFunc hσ.1 Real.sqrt).trace.re) ≤
        quantumRelEntropy hρ.1 hσ.1 := by
    intro ρ σ hρ hσ hρ_tr _
    obtain ⟨W, hrow, _, hexpand⟩ := relEntropy_eigenbasis_expand hρ.1 hσ.1
    let U := hρ.1.eigenvectorUnitary
    let V := hσ.1.eigenvectorUnitary
    let W' : Matrix m m ℂ := (U : Matrix m m ℂ)ᴴ * (V : Matrix m m ℂ)
    -- Re-expand `Tr(√ρ √σ)` directly in the same overlap matrix `W'`.
    have htr_sqrt : (hermFunc hρ.1 Real.sqrt * hermFunc hσ.1 Real.sqrt).trace.re =
        ∑ i : m, ∑ j : m, Complex.normSq (W' i j) *
          (Real.sqrt (hρ.1.eigenvalues i) * Real.sqrt (hσ.1.eigenvalues j)) := by
      unfold hermFunc
      have hcyc : ((U : Matrix m m ℂ) * Matrix.diagonal (fun i => (Real.sqrt (hρ.1.eigenvalues i) : ℂ)) *
          (U : Matrix m m ℂ)ᴴ * ((V : Matrix m m ℂ) *
          Matrix.diagonal (fun j => (Real.sqrt (hσ.1.eigenvalues j) : ℂ)) *
          (V : Matrix m m ℂ)ᴴ)).trace =
          (Matrix.diagonal (fun i => (Real.sqrt (hρ.1.eigenvalues i) : ℂ)) * (W' *
          Matrix.diagonal (fun j => (Real.sqrt (hσ.1.eigenvalues j) : ℂ)) * W'ᴴ)).trace := by
        have h1 := Matrix.trace_mul_comm (U : Matrix m m ℂ)
          (Matrix.diagonal (fun i => (Real.sqrt (hρ.1.eigenvalues i) : ℂ)) * (U : Matrix m m ℂ)ᴴ *
           ((V : Matrix m m ℂ) * Matrix.diagonal (fun j => (Real.sqrt (hσ.1.eigenvalues j) : ℂ)) *
            (V : Matrix m m ℂ)ᴴ))
        simp only [Matrix.mul_assoc] at h1 ⊢
        rw [h1]
        simp only [W', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hcyc]
      exact trace_diagonal_mul_conj_re _ _ W'
    -- Also expand `quantumRelEntropy hρ.1 hσ.1` directly in the exact same `W'`!
    have hD_eq : quantumRelEntropy hρ.1 hσ.1 =
        ∑ i : m, ∑ j : m, Complex.normSq (W' i j) *
          (hρ.1.eigenvalues i * (Real.log (hρ.1.eigenvalues i) - Real.log (hσ.1.eigenvalues j))) := by
      have hWWs : W' * W'ᴴ = 1 := by
        simp only [W', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (V : Matrix m m ℂ), unitary_mul_conjTranspose V, Matrix.one_mul,
          unitary_conjTranspose_mul U]
      have hrow' : ∀ i : m, ∑ j : m, Complex.normSq (W' i j) = 1 := fun i => by
        have h1 := congrArg (fun M : Matrix m m ℂ => (M i i).re) hWWs
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          Complex.re_sum, Complex.one_re] at h1
        exact (Finset.sum_congr rfl fun j _ => (complex_mul_star_self_re (W' i j)).symm).trans h1
      unfold quantumRelEntropy
      have ht1 : (ρ * hermFunc hρ.1 Real.log).trace.re =
          ∑ i : m, hρ.1.eigenvalues i * Real.log (hρ.1.eigenvalues i) := by
        unfold hermFunc
        conv_lhs => arg 1; arg 1; arg 1; rw [hermitian_spectral_eq hρ.1]
        have : ((U : Matrix m m ℂ) * Matrix.diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) *
            (U : Matrix m m ℂ)ᴴ * ((U : Matrix m m ℂ) *
            Matrix.diagonal (fun i => (Real.log (hρ.1.eigenvalues i) : ℂ)) *
            (U : Matrix m m ℂ)ᴴ)).trace =
            (Matrix.diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => (Real.log (hρ.1.eigenvalues i) : ℂ))).trace := by
          have h1 := Matrix.trace_mul_comm (U : Matrix m m ℂ)
            (Matrix.diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) * (U : Matrix m m ℂ)ᴴ *
             ((U : Matrix m m ℂ) * Matrix.diagonal (fun i => (Real.log (hρ.1.eigenvalues i) : ℂ)) *
              (U : Matrix m m ℂ)ᴴ))
          simp only [Matrix.mul_assoc] at h1 ⊢
          rw [h1, unitary_conjTranspose_mul U, Matrix.mul_one,
            ← Matrix.mul_assoc (U : Matrix m m ℂ)ᴴ (U : Matrix m m ℂ) _,
            unitary_conjTranspose_mul U, Matrix.one_mul]
        rw [this]
        simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul_diagonal]
      have ht2 : (ρ * hermFunc hσ.1 Real.log).trace.re =
          ∑ i : m, ∑ j : m, Complex.normSq (W' i j) *
            (hρ.1.eigenvalues i * Real.log (hσ.1.eigenvalues j)) := by
        unfold hermFunc
        conv_lhs => arg 1; arg 1; arg 1; rw [hermitian_spectral_eq hρ.1]
        have h1 := Matrix.trace_mul_comm (U : Matrix m m ℂ)
          (Matrix.diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) * (U : Matrix m m ℂ)ᴴ *
           ((V : Matrix m m ℂ) * Matrix.diagonal (fun j => (Real.log (hσ.1.eigenvalues j) : ℂ)) *
            (V : Matrix m m ℂ)ᴴ))
        simp only [Matrix.mul_assoc] at h1 ⊢
        have hc : ((U : Matrix m m ℂ) * (Matrix.diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) *
            ((U : Matrix m m ℂ)ᴴ * ((V : Matrix m m ℂ) *
            (Matrix.diagonal (fun j => (Real.log (hσ.1.eigenvalues j) : ℂ)) * (V : Matrix m m ℂ)ᴴ))))).trace =
            (Matrix.diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) *
            (W' * Matrix.diagonal (fun j => (Real.log (hσ.1.eigenvalues j) : ℂ)) * W'ᴴ)).trace := by
          rw [h1]; simp only [W', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [hc]
        exact trace_diagonal_mul_conj_re
          (fun i => hρ.1.eigenvalues i)
          (fun j => Real.log (hσ.1.eigenvalues j)) W'
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, ht1, ht2]
      calc ∑ i, hρ.1.eigenvalues i * Real.log (hρ.1.eigenvalues i) -
            ∑ i, ∑ j, Complex.normSq (W' i j) * (hρ.1.eigenvalues i * Real.log (hσ.1.eigenvalues j))
          = ∑ i, (∑ j, Complex.normSq (W' i j)) * (hρ.1.eigenvalues i * Real.log (hρ.1.eigenvalues i)) -
            ∑ i, ∑ j, Complex.normSq (W' i j) * (hρ.1.eigenvalues i * Real.log (hσ.1.eigenvalues j)) := by
              simp_rw [hrow', one_mul]
        _ = _ := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
    -- Apply Jensen's inequality to concave `Real.log` with weights `p (i, j) = normSq (W' i j) * λ_i`
    -- and positive values `x (i, j) = √(ν_j / λ_i)`!
    have hρ_pos : ∀ i, 0 < hρ.1.eigenvalues i := hρ.eigenvalues_pos
    have hσ_pos : ∀ j, 0 < hσ.1.eigenvalues j := hσ.eigenvalues_pos
    have hrow' : ∀ i : m, ∑ j : m, Complex.normSq (W' i j) = 1 := by
      have hWWs : W' * W'ᴴ = 1 := by
        simp only [W', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (V : Matrix m m ℂ), unitary_mul_conjTranspose V, Matrix.one_mul,
          unitary_conjTranspose_mul U]
      intro i
      have h1 := congrArg (fun M : Matrix m m ℂ => (M i i).re) hWWs
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.re_sum, Complex.one_re] at h1
      exact (Finset.sum_congr rfl fun j _ => (complex_mul_star_self_re (W' i j)).symm).trans h1
    let p : m × m → ℝ := fun q => Complex.normSq (W' q.1 q.2) * hρ.1.eigenvalues q.1
    let x : m × m → ℝ := fun q => Real.sqrt (hσ.1.eigenvalues q.2 / hρ.1.eigenvalues q.1)
    have hp_nn : ∀ q ∈ (Finset.univ : Finset (m × m)), 0 ≤ p q := fun q _ =>
      mul_nonneg (Complex.normSq_nonneg _) (hρ_pos q.1).le
    have hp_sum : ∑ q : m × m, p q = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [p, ← Finset.sum_mul, hrow', one_mul]
      rw [eigenvalues_sum_eq_trace_re, hρ_tr, Complex.one_re]
    have hx_mem : ∀ q ∈ (Finset.univ : Finset (m × m)), x q ∈ Set.Ioi (0 : ℝ) := fun q _ =>
      Real.sqrt_pos.mpr (div_pos (hσ_pos q.2) (hρ_pos q.1))
    have hj := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum hp_nn hp_sum hx_mem
    simp only [smul_eq_mul] at hj
    have hlhs_eq : ∑ q : m × m, p q * x q =
        (hermFunc hρ.1 Real.sqrt * hermFunc hσ.1 Real.sqrt).trace.re := by
      rw [htr_sqrt, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [p, x]
      rw [Real.sqrt_div (hσ_pos j).le]
      have hs : Real.sqrt (hρ.1.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr (hρ_pos i)).ne'
      have hsq : Real.sqrt (hρ.1.eigenvalues i) * Real.sqrt (hρ.1.eigenvalues i) = hρ.1.eigenvalues i :=
        Real.mul_self_sqrt (hρ_pos i).le
      calc Complex.normSq (W' i j) * hρ.1.eigenvalues i *
            (Real.sqrt (hσ.1.eigenvalues j) / Real.sqrt (hρ.1.eigenvalues i))
          = Complex.normSq (W' i j) * (Real.sqrt (hρ.1.eigenvalues i) * Real.sqrt (hρ.1.eigenvalues i)) *
              (Real.sqrt (hσ.1.eigenvalues j) / Real.sqrt (hρ.1.eigenvalues i)) := by rw [hsq]
        _ = Complex.normSq (W' i j) *
              (Real.sqrt (hρ.1.eigenvalues i) * Real.sqrt (hσ.1.eigenvalues j)) := by
              field_simp [hs]; ring
    have hrhs_eq : ∑ q : m × m, p q * Real.log (x q) = -(1 / 2 : ℝ) * quantumRelEntropy hρ.1 hσ.1 := by
      rw [hD_eq, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [p, x]
      rw [Real.log_sqrt (div_pos (hσ_pos j) (hρ_pos i)).le,
        Real.log_div (hσ_pos j).ne' (hρ_pos i).ne']
      ring
    rw [hlhs_eq, hrhs_eq] at hj
    linarith
  exact le_min (hone hτ hω hτ_tr hω_tr) (by
    have hcomm : (hermFunc hω.1 Real.sqrt * hermFunc hτ.1 Real.sqrt).trace.re =
        (hermFunc hτ.1 Real.sqrt * hermFunc hω.1 Real.sqrt).trace.re := by
      rw [Matrix.trace_mul_comm]
    simpa [hcomm] using hone hω hτ hω_tr hτ_tr)

end Affinity

/-! ### 2. Spectral Width and Theorem 2 (`thm:isit_spectral`) -/

section SpectralWidth

variable {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]

/-- Largest eigenvalue `λ_max(H)` of a Hermitian matrix `H`. -/
noncomputable def maxEig {H : Matrix m m ℂ} (hH : H.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues

/-- Smallest eigenvalue `λ_min(H)` of a Hermitian matrix `H`. -/
noncomputable def minEig {H : Matrix m m ℂ} (hH : H.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues

/-- Spectral width `λ_max(H) - λ_min(H)` of a Hermitian matrix `H`. -/
noncomputable def spectralWidth {H : Matrix m m ℂ} (hH : H.IsHermitian) : ℝ :=
  maxEig hH - minEig hH

lemma spectralWidth_nonneg {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    0 ≤ spectralWidth hH := by
  unfold spectralWidth maxEig minEig
  obtain ⟨i⟩ := ‹Nonempty m›
  have h1 := Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)
  have h2 := Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)
  linarith

lemma spectralWidth_le_two_opNorm {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    spectralWidth hH ≤ 2 * opNorm H := by
  unfold spectralWidth maxEig minEig
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hH.eigenvalues
  obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
  rw [himax, himin]
  have h1 := abs_eig_le_opNorm hH imax
  have h2 := abs_eig_le_opNorm hH imin
  linarith [le_abs_self (hH.eigenvalues imax), neg_abs_le (hH.eigenvalues imin)]

lemma trace_posSemidef_mul_le_maxEig {ρ A : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) (hA : A.IsHermitian) :
    (ρ * A).trace.re ≤ maxEig hA :=
  trace_posSemidef_mul_le_max_eig hρ hρ_tr hA

lemma minEig_le_trace_posSemidef_mul {ρ A : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) (hA : A.IsHermitian) :
    minEig hA ≤ (ρ * A).trace.re :=
  min_eig_le_trace_posSemidef_mul hρ hρ_tr hA

end SpectralWidth

section DeltaLambda

variable {IL IR : Type*} [Fintype IL] [DecidableEq IL] [Nonempty IL]
  [Fintype IR] [DecidableEq IR] [Nonempty IR]

/-- Eq. (5): Crossing spectral width `Δ_λ(H; L | R)`. -/
noncomputable def deltaLambda (H : Matrix (IL × IR) (IL × IR) ℂ) : ℝ :=
  sInf {c : ℝ | ∃ T : DecompTriple H, c = spectralWidth T.hW}

lemma deltaLambda_nonempty {H : Matrix (IL × IR) (IL × IR) ℂ} (hH : H.IsHermitian) :
    {c : ℝ | ∃ T : DecompTriple H, c = spectralWidth T.hW}.Nonempty :=
  ⟨_, DecompTriple.trivial hH, rfl⟩

lemma deltaLambda_bddBelow (H : Matrix (IL × IR) (IL × IR) ℂ) :
    BddBelow {c : ℝ | ∃ T : DecompTriple H, c = spectralWidth T.hW} :=
  ⟨0, by rintro _ ⟨T, rfl⟩; exact spectralWidth_nonneg T.hW⟩

lemma deltaLambda_nonneg (H : Matrix (IL × IR) (IL × IR) ℂ) :
    0 ≤ deltaLambda H :=
  Real.sInf_nonneg (by rintro _ ⟨T, rfl⟩; exact spectralWidth_nonneg T.hW)

lemma deltaLambda_le_triple {H : Matrix (IL × IR) (IL × IR) ℂ} (T : DecompTriple H) :
    deltaLambda H ≤ spectralWidth T.hW :=
  csInf_le (deltaLambda_bddBelow H) ⟨T, rfl⟩

private lemma hermFunc_sqrt_gibbs {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (β : ℝ) :
    hermFunc (gibbsState_posDef hM β).1 Real.sqrt =
      ((Real.sqrt (Z_beta M β))⁻¹ : ℂ) • A_beta M β := by
  set hρ := (gibbsState_posDef hM β).1
  have hsq_eq : hermFunc hρ Real.sqrt * hermFunc hρ Real.sqrt = gibbsState M β := by
    rw [hermFunc_mul]
    unfold hermFunc
    have hd : (fun i => ((Real.sqrt (hρ.eigenvalues i) * Real.sqrt (hρ.eigenvalues i) : ℝ) : ℂ)) =
        (fun i => (hρ.eigenvalues i : ℂ)) := by
      funext i
      exact congrArg Complex.ofReal (Real.mul_self_sqrt ((gibbsState_posDef hM β).eigenvalues_pos i).le)
    rw [hd]
    exact (hermitian_spectral_eq hρ).symm
  have hA_sq : (((Real.sqrt (Z_beta M β))⁻¹ : ℂ) • A_beta M β) *
      (((Real.sqrt (Z_beta M β))⁻¹ : ℂ) • A_beta M β) = gibbsState M β := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hpos : 0 < Z_beta M β := Z_beta_pos hM β
    have hinv : ((Real.sqrt (Z_beta M β))⁻¹ : ℂ) * ((Real.sqrt (Z_beta M β))⁻¹ : ℂ) =
        (Z_beta M β : ℂ)⁻¹ := by
      have hr : (Real.sqrt (Z_beta M β))⁻¹ * (Real.sqrt (Z_beta M β))⁻¹ = (Z_beta M β)⁻¹ := by
        rw [← _root_.mul_inv_rev, Real.mul_self_sqrt hpos.le]
      exact_mod_cast hr
    rw [hinv]
    unfold A_beta gibbsState
    rw [← boltzmannOp_add]; ring_nf
  set B := ((Real.sqrt (Z_beta M β))⁻¹ : ℂ) • A_beta M β
  have hB_pos : B.PosDef := by
    have hc : (Real.sqrt (Z_beta M β))⁻¹ > 0 := inv_pos.mpr (Real.sqrt_pos.mpr (Z_beta_pos hM β))
    have hA_pos := boltzmannOp_posDef hM (β / 2)
    refine ⟨by simp [B, A_beta, Matrix.IsHermitian, Matrix.conjTranspose_smul, hA_pos.1.eq], fun x hx => ?_⟩
    have hmul : B.mulVec x = (((Real.sqrt (Z_beta M β))⁻¹ : ℝ) : ℂ) • (A_beta M β).mulVec x := by
      ext i; simp [B, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hmul, dotProduct_smul, smul_eq_mul]
    have hbx := Complex.lt_def.mp (hA_pos.2 x hx)
    rw [Complex.lt_def]
    constructor
    · simp [Complex.mul_re]; exact mul_pos hc hbx.1
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact (mul_eq_zero_of_right _ hbx.2.symm).symm
  have hB_comm : B * hermFunc hρ Real.sqrt = hermFunc hρ Real.sqrt * B := by
    have hBB2 : B * (B * B) = (B * B) * B := by rw [Matrix.mul_assoc]
    rw [hA_sq] at hBB2
    let U := hρ.eigenvectorUnitary
    have hdiag_comm : ((U : Matrix n n ℂ)ᴴ * B * (U : Matrix n n ℂ)) *
        Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) =
        Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
        ((U : Matrix n n ℂ)ᴴ * B * (U : Matrix n n ℂ)) := by
      have h1 := congrArg (fun X => (U : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)) hBB2
      have hρ_eq := hermitian_spectral_eq hρ
      conv_lhs at h1 => rw [hρ_eq]
      conv_rhs at h1 => rw [hρ_eq]
      calc ((U : Matrix n n ℂ)ᴴ * B * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ))
          = (U : Matrix n n ℂ)ᴴ * (B * ((U : Matrix n n ℂ) *
              Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * (U : Matrix n n ℂ)ᴴ)) *
              (U : Matrix n n ℂ) := by
              simp only [Matrix.mul_assoc, unitary_conjTranspose_mul U, Matrix.mul_one]
        _ = (U : Matrix n n ℂ)ᴴ * (((U : Matrix n n ℂ) *
              Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * (U : Matrix n n ℂ)ᴴ) * B) *
              (U : Matrix n n ℂ) := h1
        _ = Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * B * (U : Matrix n n ℂ)) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (U : Matrix n n ℂ)ᴴ (U : Matrix n n ℂ) _,
                unitary_conjTranspose_mul U, Matrix.one_mul]
    have hsqrt_comm : ((U : Matrix n n ℂ)ᴴ * B * (U : Matrix n n ℂ)) *
        Matrix.diagonal (fun i => (Real.sqrt (hρ.eigenvalues i) : ℂ)) =
        Matrix.diagonal (fun i => (Real.sqrt (hρ.eigenvalues i) : ℂ)) *
        ((U : Matrix n n ℂ)ᴴ * B * (U : Matrix n n ℂ)) := by
      ext i j
      have hij := congrArg (fun X : Matrix n n ℂ => X i j) hdiag_comm
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
      by_cases he : hρ.eigenvalues i = hρ.eigenvalues j
      · rw [he]; ring
      · have hz : ((U : Matrix n n ℂ)ᴴ * B * (U : Matrix n n ℂ)) i j = 0 := by
          have : ((hρ.eigenvalues j - hρ.eigenvalues i : ℝ) : ℂ) *
              ((U : Matrix n n ℂ)ᴴ * B * (U : Matrix n n ℂ)) i j = 0 := by
            push_cast; linear_combination hij
          have hne : ((hρ.eigenvalues j - hρ.eigenvalues i : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm he))
          exact (mul_eq_zero.mp this).resolve_left hne
        simp [hz]
    have h1 := congrArg (fun X => (U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ) hsqrt_comm
    unfold hermFunc
    calc B * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.sqrt (hρ.eigenvalues i) : ℂ)) * (U : Matrix n n ℂ)ᴴ)
        = (U : Matrix n n ℂ) * (((U : Matrix n n ℂ)ᴴ * B * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (Real.sqrt (hρ.eigenvalues i) : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (U : Matrix n n ℂ) (U : Matrix n n ℂ)ᴴ,
              unitary_mul_conjTranspose U, Matrix.one_mul]
      _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (Real.sqrt (hρ.eigenvalues i) : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * B * (U : Matrix n n ℂ))) * (U : Matrix n n ℂ)ᴴ := h1
      _ = ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.sqrt (hρ.eigenvalues i) : ℂ)) * (U : Matrix n n ℂ)ᴴ) * B := by
            simp only [Matrix.mul_assoc]
            rw [unitary_mul_conjTranspose U, Matrix.mul_one]
  set S := hermFunc hρ Real.sqrt
  have hS_pos : S.PosDef := by
    unfold S hermFunc
    refine posDef_mul_mul_conjTranspose_of_unitary ?_ hρ.eigenvectorUnitary
    exact Matrix.posDef_diagonal_iff.mpr fun i => by
      exact_mod_cast Real.sqrt_pos.mpr ((gibbsState_posDef hM β).eigenvalues_pos i)
  have hdiff_mul : (S - B) * (S + B) = 0 := by
    rw [sub_mul, mul_add, mul_add, hsq_eq, hA_sq, hB_comm]; abel
  have hSB_pd : (S + B).PosDef := hS_pos.add hB_pos
  by_contra hne
  have hD_herm : (S - B).IsHermitian := hS_pos.1.sub hB_pos.1
  have hcol : ∃ x : n → ℂ, (S - B).mulVec x ≠ 0 := by
    by_contra h; push_neg at h; apply hne; ext i j
    have := congrFun (h (Pi.single j 1)) i
    simp [Matrix.mulVec_single, sub_eq_zero] at this
    exact this
  obtain ⟨x, hx⟩ := hcol
  have hpos := Complex.lt_def.mp (hSB_pd.2 ((S - B).mulVec x) hx)
  have hzero : star ((S - B).mulVec x) ⬝ᵥ (S + B).mulVec ((S - B).mulVec x) = 0 := by
    rw [Matrix.star_mulVec, hD_herm.eq, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hdiff_mul]
    simp
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos.1

private lemma euclidean_rayleigh_le_maxEig {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {M : Matrix m m ℂ} (hM : M.IsHermitian) (v : EuclideanSpace ℂ m) (hv : ‖v‖ = 1) :
    (@inner ℂ _ _ v (Matrix.toEuclideanLin M v)).re ≤ maxEig hM := by
  let U := hM.eigenvectorUnitary
  let w : EuclideanSpace ℂ m := Matrix.toEuclideanLin (U : Matrix m m ℂ)ᴴ v
  have hw_norm : ‖w‖ ^ 2 = 1 := by
    rw [← euclidean_inner_self_re, euclidean_inner_mulVec]
    have hUU : Matrix.toEuclideanLin (U : Matrix m m ℂ)ᴴᴴ
        (Matrix.toEuclideanLin (U : Matrix m m ℂ)ᴴ v) = v := by
      rw [Matrix.conjTranspose_conjTranspose]
      ext i
      change ((U : Matrix m m ℂ).mulVec ((U : Matrix m m ℂ)ᴴ.mulVec (v : m → ℂ))) i = v i
      rw [Matrix.mulVec_mulVec, unitary_mul_conjTranspose, Matrix.one_mulVec]
    rw [hUU, euclidean_inner_self_re, hv, one_pow]
  have hquad : (@inner ℂ _ _ v (Matrix.toEuclideanLin M v)).re =
      ∑ i : m, Complex.normSq (w i) * hM.eigenvalues i := by
    conv_lhs => rw [hermitian_spectral_eq hM]
    have h1 : Matrix.toEuclideanLin ((U : Matrix m m ℂ) *
        Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * (U : Matrix m m ℂ)ᴴ) v =
        Matrix.toEuclideanLin (U : Matrix m m ℂ)
          (Matrix.toEuclideanLin (Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))) w) := by
      ext i; simp [w, Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, euclidean_inner_mulVec, EuclideanSpace.inner_eq_star_dotProduct]
    have hre_sum : (star (w : m → ℂ) ⬝ᵥ
        ((Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))).mulVec (w : m → ℂ))).re =
        ∑ i : m, ((hM.eigenvalues i : ℂ) * w i * star (w i)).re := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Complex.re_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => by congr 1; ring
    change (star (w : m → ℂ) ⬝ᵥ
      ((Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))).mulVec (w : m → ℂ))).re = _
    rw [hre_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hw_s : w i * star (w i) = (Complex.normSq (w i) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    have h2 : (hM.eigenvalues i : ℂ) * w i * star (w i) =
        ((Complex.normSq (w i) * hM.eigenvalues i : ℝ) : ℂ) := by
      calc (hM.eigenvalues i : ℂ) * w i * star (w i)
          = (w i * star (w i)) * (hM.eigenvalues i : ℂ) := by ring
        _ = ((Complex.normSq (w i) * hM.eigenvalues i : ℝ) : ℂ) := by rw [hw_s]; push_cast; ring
    rw [h2, Complex.ofReal_re]
  rw [hquad]
  calc ∑ i, Complex.normSq (w i) * hM.eigenvalues i
      ≤ ∑ i, Complex.normSq (w i) * maxEig hM :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (Finset.le_sup' hM.eigenvalues (Finset.mem_univ i)) (Complex.normSq_nonneg _)
    _ = (∑ i, Complex.normSq (w i)) * maxEig hM := (Finset.sum_mul _ _ _).symm
    _ = maxEig hM := by rw [← euclidean_norm_sq, hw_norm, one_mul]

/-- Variational overlap inequality:
    `Re Tr(√ρ_0 √ρ_β) ≤ √(max eig of ρ_{L L̄})` for any decoupled `K_0 = K_L ⊗ 1 + 1 ⊗ K_R`. -/
lemma overlap_le_sqrt_maxEig_marginal
    {KL : Matrix IL IL ℂ} {KR : Matrix IR IR ℂ} {H : Matrix (IL × IR) (IL × IR) ℂ}
    (hKL : KL.IsHermitian) (hKR : KR.IsHermitian) (hH : H.IsHermitian) (β : ℝ) :
    (hermFunc (gibbsState_posDef (decoupledOp_isHermitian hKL hKR) β).1 Real.sqrt *
      hermFunc (gibbsState_posDef hH β).1 Real.sqrt).trace.re ≤
      Real.sqrt (maxEig (purifiedMarginalLL_isHermitian H β)) := by
  let K0 := decoupledOp KL KR
  have hK0 : K0.IsHermitian := decoupledOp_isHermitian hKL hKR
  rw [hermFunc_sqrt_gibbs (decoupledOp_isHermitian hKL hKR) β, hermFunc_sqrt_gibbs hH β]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hZ0 : 0 < Z_beta K0 β := Z_beta_pos hK0 β
  have hZ : 0 < Z_beta H β := Z_beta_pos hH β
  have hsc_nn : 0 ≤ (Real.sqrt (Z_beta K0 β))⁻¹ * (Real.sqrt (Z_beta H β))⁻¹ := by positivity
  have hre_eq : ((((Real.sqrt (Z_beta K0 β))⁻¹ : ℂ) * ((Real.sqrt (Z_beta H β))⁻¹ : ℂ)) •
      (A_beta K0 β * A_beta H β)).trace.re =
      ((Real.sqrt (Z_beta K0 β))⁻¹ * (Real.sqrt (Z_beta H β))⁻¹) *
        (A_beta K0 β * A_beta H β).trace.re := by
    rw [Matrix.trace_smul, smul_eq_mul]
    have hcast : ((Real.sqrt (Z_beta K0 β))⁻¹ : ℂ) * ((Real.sqrt (Z_beta H β))⁻¹ : ℂ) =
        (((Real.sqrt (Z_beta K0 β))⁻¹ * (Real.sqrt (Z_beta H β))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre_eq]
  -- Vectorize `A_beta K0 β = A_L ⊗ₖ A_R`, so `Tr(A_K0 A_H) = ⟨v_L, C v_R⟩` where `C = bipartiteRearrange (A_H)`!
  set AL := A_beta KL β
  set AR := A_beta KR β
  set C := bipartiteRearrange (A_beta H β)
  have hAK0 : A_beta K0 β = AL ⊗ₖ AR := boltzmannOp_kronecker_sum KL KR (β / 2)
  let vL : EuclideanSpace ℂ (IL × IL) :=
    WithLp.equiv 2 _ |>.symm (fun p => ((Real.sqrt (Z_beta KL β))⁻¹ : ℂ) * AL p.1 p.2)
  let vR : EuclideanSpace ℂ (IR × IR) :=
    WithLp.equiv 2 _ |>.symm (fun p => ((Real.sqrt (Z_beta KR β))⁻¹ : ℂ) * AR p.2 p.1)
  have hvL_norm : ‖vL‖ = 1 := by
    have hsq : ‖vL‖ ^ 2 = 1 := by
      rw [euclidean_norm_sq]
      simp only [vL, WithLp.equiv_symm_pi_apply, Complex.normSq_mul, Complex.normSq_ofReal]
      rw [← Finset.mul_sum]
      have hhs : ∑ p : IL × IL, Complex.normSq (AL p.1 p.2) = Z_beta KL β := by
        rw [Fintype.sum_prod_type, ← hsNorm_sq, hsNorm_A_beta_sq hKL β]
      rw [hhs]
      have hpos : 0 < Z_beta KL β := Z_beta_pos hKL β
      rw [← Complex.ofReal_inv, Complex.normSq_ofReal, ← _root_.mul_inv_rev,
        Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    nlinarith [norm_nonneg vL]
  have hvR_norm : ‖vR‖ = 1 := by
    have hsq : ‖vR‖ ^ 2 = 1 := by
      rw [euclidean_norm_sq]
      simp only [vR, WithLp.equiv_symm_pi_apply, Complex.normSq_mul, Complex.normSq_ofReal]
      rw [← Finset.mul_sum]
      have hhs : ∑ p : IR × IR, Complex.normSq (AR p.2 p.1) = Z_beta KR β := by
        rw [Fintype.sum_prod_type, Finset.sum_comm, ← hsNorm_sq, hsNorm_A_beta_sq hKR β]
      rw [hhs]
      have hpos : 0 < Z_beta KR β := Z_beta_pos hKR β
      rw [← Complex.ofReal_inv, Complex.normSq_ofReal, ← _root_.mul_inv_rev,
        Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    nlinarith [norm_nonneg vR]
  set Ctilde := ((Real.sqrt (Z_beta H β))⁻¹ : ℂ) • C
  have hinner_eq : ((Real.sqrt (Z_beta K0 β))⁻¹ * (Real.sqrt (Z_beta H β))⁻¹) *
      (A_beta K0 β * A_beta H β).trace.re =
      (@inner ℂ _ _ vL (Matrix.toEuclideanLin Ctilde vR)).re := by
    have hZK0 : Real.sqrt (Z_beta K0 β) = Real.sqrt (Z_beta KL β) * Real.sqrt (Z_beta KR β) := by
      rw [show Z_beta K0 β = Z_beta KL β * Z_beta KR β from Z_beta_kronecker_sum hKL hKR β,
        Real.sqrt_mul (Z_beta_pos hKL β).le]
    have hAL_h : ∀ i j : IL, star (AL i j) = AL j i := fun i j => by
      have := congrArg (fun M : Matrix IL IL ℂ => M j i) (boltzmannOp_isHermitian hKL (β / 2)).eq
      simpa [Matrix.conjTranspose_apply] using this
    have hc : ((((Real.sqrt (Z_beta K0 β))⁻¹ * (Real.sqrt (Z_beta H β))⁻¹ : ℝ) : ℂ) *
        (A_beta K0 β * A_beta H β).trace) =
        @inner ℂ _ _ vL (Matrix.toEuclideanLin Ctilde vR) := by
      rw [hZK0, hAK0, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Matrix.toEuclideanLin_apply, Matrix.mulVec, vL, vR, Ctilde, C,
        WithLp.equiv_symm_pi_apply, Equiv.apply_symm_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, bipartiteRearrange, Finset.mul_sum, Finset.sum_mul,
        Pi.star_apply, star_inv₀, StarMul.star_mul, Complex.star_def, Complex.conj_ofReal, hAL_h, _root_.mul_inv_rev]
      trans (∑ iL : IL, ∑ jL : IL, ∑ iR : IR, ∑ jR : IR,
        (((Real.sqrt (Z_beta KR β))⁻¹ * (Real.sqrt (Z_beta KL β))⁻¹ *
          (Real.sqrt (Z_beta H β))⁻¹ : ℝ) : ℂ) *
          ((AL iL jL * AR iR jR) * A_beta H β (jL, jR) (iL, iR)))
      · refine Finset.sum_congr rfl fun iL _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun iL _ => Finset.sum_congr rfl fun jL _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun iR _ => Finset.sum_congr rfl fun jR _ => ?_
        push_cast; ring
    have hre_c := congrArg Complex.re hc
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hre_c
  rw [hinner_eq]
  have hsq_le : ‖@inner ℂ _ _ vL (Matrix.toEuclideanLin Ctilde vR)‖ ^ 2 ≤
      maxEig (purifiedMarginalLL_isHermitian H β) := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (Matrix.toEuclideanLin Ctildeᴴ vL) vR
    rw [← euclidean_inner_mulVec, hvR_norm, mul_one] at hcs
    have hnorm_sq : ‖Matrix.toEuclideanLin Ctildeᴴ vL‖ ^ 2 =
        (@inner ℂ _ _ vL (Matrix.toEuclideanLin (purifiedMarginalLL H β) vL)).re := by
      have hmul_eq : Ctilde * Ctildeᴴ = purifiedMarginalLL H β := by
        simp only [Ctilde, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          purifiedMarginalLL, star_inv₀, Complex.star_def, Complex.conj_ofReal]
        congr 1
        have : (Real.sqrt (Z_beta H β))⁻¹ * (Real.sqrt (Z_beta H β))⁻¹ = (Z_beta H β)⁻¹ := by
          rw [← _root_.mul_inv_rev, Real.mul_self_sqrt hZ.le]
        exact_mod_cast this
      have hvec_eq : Matrix.toEuclideanLin Ctildeᴴᴴ (Matrix.toEuclideanLin Ctildeᴴ vL) =
          Matrix.toEuclideanLin (purifiedMarginalLL H β) vL := by
        rw [Matrix.conjTranspose_conjTranspose, ← hmul_eq]
        ext i
        exact congrFun (Matrix.mulVec_mulVec (vL : IL × IL → ℂ) Ctilde Ctildeᴴ) i
      rw [← euclidean_inner_self_re, euclidean_inner_mulVec, hvec_eq]
      rw [← Complex.conj_re (@inner ℂ _ _ vL (Matrix.toEuclideanLin (purifiedMarginalLL H β) vL)),
        inner_conj_symm]
    calc ‖@inner ℂ _ _ vL (Matrix.toEuclideanLin Ctilde vR)‖ ^ 2
        ≤ ‖Matrix.toEuclideanLin Ctildeᴴ vL‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
      _ = (@inner ℂ _ _ vL (Matrix.toEuclideanLin (purifiedMarginalLL H β) vL)).re := hnorm_sq
      _ ≤ maxEig (purifiedMarginalLL_isHermitian H β) :=
            euclidean_rayleigh_le_maxEig (purifiedMarginalLL_isHermitian H β) vL hvL_norm
  calc (@inner ℂ _ _ vL (Matrix.toEuclideanLin Ctilde vR)).re
      ≤ ‖@inner ℂ _ _ vL (Matrix.toEuclideanLin Ctilde vR)‖ := complex_re_le_norm _
    _ = Real.sqrt (‖@inner ℂ _ _ vL (Matrix.toEuclideanLin Ctilde vR)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (maxEig (purifiedMarginalLL_isHermitian H β)) := Real.sqrt_le_sqrt hsq_le

private lemma trace_sqrt_mul_sqrt_pos
    {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    0 < (hermFunc hρ.1 Real.sqrt * hermFunc hσ.1 Real.sqrt).trace.re := by
  let U := hρ.1.eigenvectorUnitary
  let V := hσ.1.eigenvectorUnitary
  let W : Matrix m m ℂ := (U : Matrix m m ℂ)ᴴ * (V : Matrix m m ℂ)
  let a : m → ℝ := fun i => Real.sqrt (hρ.1.eigenvalues i)
  let b : m → ℝ := fun j => Real.sqrt (hσ.1.eigenvalues j)
  have hsum : (hermFunc hρ.1 Real.sqrt * hermFunc hσ.1 Real.sqrt).trace.re =
      ∑ i : m, ∑ j : m, Complex.normSq (W i j) * (a i * b j) := by
    have hcyc : ((U : Matrix m m ℂ) * Matrix.diagonal (fun i => (a i : ℂ)) * (U : Matrix m m ℂ)ᴴ *
        ((V : Matrix m m ℂ) * Matrix.diagonal (fun j => (b j : ℂ)) * (V : Matrix m m ℂ)ᴴ)).trace =
        (Matrix.diagonal (fun i => (a i : ℂ)) *
        (W * Matrix.diagonal (fun j => (b j : ℂ)) * Wᴴ)).trace := by
      have h1 := Matrix.trace_mul_comm (U : Matrix m m ℂ)
        (Matrix.diagonal (fun i => (a i : ℂ)) * (U : Matrix m m ℂ)ᴴ *
         ((V : Matrix m m ℂ) * Matrix.diagonal (fun j => (b j : ℂ)) * (V : Matrix m m ℂ)ᴴ))
      simp only [Matrix.mul_assoc] at h1 ⊢
      rw [h1]
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    change (((U : Matrix m m ℂ) * Matrix.diagonal (fun i => (a i : ℂ)) * (U : Matrix m m ℂ)ᴴ) *
      ((V : Matrix m m ℂ) * Matrix.diagonal (fun j => (b j : ℂ)) * (V : Matrix m m ℂ)ᴴ)).trace.re = _
    rw [hcyc]
    exact trace_diagonal_mul_conj_re a b W
  rw [hsum]
  let f : m → m → ℝ := fun i j => Complex.normSq (W i j) * (a i * b j)
  change 0 < ∑ i : m, ∑ j : m, f i j
  have hf_nn : ∀ i j : m, 0 ≤ f i j := fun i j =>
    mul_nonneg (Complex.normSq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  obtain ⟨i0⟩ := (inferInstance : Nonempty m)
  have hWWs : W * Wᴴ = 1 := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Matrix m m ℂ) (V : Matrix m m ℂ)ᴴ _,
      unitary_mul_conjTranspose V, Matrix.one_mul, unitary_conjTranspose_mul U]
  have hrow0 : ∑ j : m, Complex.normSq (W i0 j) = 1 := by
    have h1 := congrArg (fun M : Matrix m m ℂ => (M i0 i0).re) hWWs
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.re_sum, Complex.one_re] at h1
    exact (Finset.sum_congr rfl fun j _ => (complex_mul_star_self_re (W i0 j)).symm).trans h1
  obtain ⟨j0, hj0⟩ : ∃ j : m, 0 < Complex.normSq (W i0 j) := by
    by_contra h; push_neg at h
    have : ∑ j : m, Complex.normSq (W i0 j) = 0 :=
      Finset.sum_eq_zero fun j _ => le_antisymm (h j) (Complex.normSq_nonneg _)
    linarith
  have ht_pos : 0 < f i0 j0 :=
    mul_pos hj0 (mul_pos (Real.sqrt_pos.mpr (hρ.eigenvalues_pos i0))
      (Real.sqrt_pos.mpr (hσ.eigenvalues_pos j0)))
  have hle1 : f i0 j0 ≤ ∑ j : m, f i0 j :=
    Finset.single_le_sum (fun j _ => hf_nn i0 j) (Finset.mem_univ j0)
  have hle2 : ∑ j : m, f i0 j ≤ ∑ i : m, ∑ j : m, f i j :=
    Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hf_nn i j) (Finset.mem_univ i0)
  exact lt_of_lt_of_le ht_pos (hle1.trans hle2)

/-- **Theorem 2 at `α = ∞`** (`thm:isit_spectral`, `thm_spectral_inf`):
    `S_∞(Ψ_β; L L̄) ≤ (β / 2) · Δ_λ(H; L | R)`. -/
theorem thm_spectral_inf {H : Matrix (IL × IR) (IL × IR) ℂ}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 ≤ β) :
    purifiedMinEntropy H β ≤ (β / 2) * deltaLambda H := by
  have htriple : ∀ T : DecompTriple H,
      purifiedMinEntropy H β ≤ (β / 2) * spectralWidth T.hW := by
    intro T
    set K0 := decoupledOp T.KL T.KR
    have hK0 : K0.IsHermitian := T.hK0
    have hρ0_pd := gibbsState_posDef hK0 β
    have hρ_pd := gibbsState_posDef hH β
    have hρ0_tr := gibbsState_trace hK0 β
    have hρ_tr := gibbsState_trace hH β
    have hov := overlap_le_sqrt_maxEig_marginal T.hKL T.hKR hH β
    have haff := lem_affinity hρ0_pd hρ_pd hρ0_tr hρ_tr
    have hov_pos : 0 < (hermFunc hρ0_pd.1 Real.sqrt * hermFunc hρ_pd.1 Real.sqrt).trace.re :=
      trace_sqrt_mul_sqrt_pos hρ0_pd hρ_pd
    have hSinf_le : purifiedMinEntropy H β ≤
        -2 * Real.log ((hermFunc hρ0_pd.1 Real.sqrt * hermFunc hρ_pd.1 Real.sqrt).trace.re) := by
      unfold purifiedMinEntropy minEntropy
      have hmax_eq : Finset.univ.sup' Finset.univ_nonempty (purifiedMarginalLL_isHermitian H β).eigenvalues =
          maxEig (purifiedMarginalLL_isHermitian H β) := rfl
      rw [hmax_eq]
      have hlog := Real.log_le_log hov_pos hov
      rw [Real.log_sqrt (by
        obtain ⟨i0⟩ := (inferInstance : Nonempty (IL × IL))
        exact (purifiedMarginalLL_eigs_nonneg hH β i0).trans
          (Finset.le_sup' _ (Finset.mem_univ i0)))] at hlog
      linarith
    have hD1 := quantumRelEntropy_gibbs_eq hK0 hH T.eq_sum β
    have hD2 := quantumRelEntropy_gibbs_eq hH hK0 (show H + (-T.W) = K0 by
      have hT := T.eq_sum
      calc H + (-T.W) = (K0 + T.W) + (-T.W) := by rw [hT]
        _ = K0 := by abel) β
    have hlog_inv : Real.log (Z_beta H β / Z_beta K0 β) = -Real.log (Z_beta K0 β / Z_beta H β) := by
      rw [← Real.log_inv, inv_div]
    have havg : (1 / 2 : ℝ) * (quantumRelEntropy hρ0_pd.1 hρ_pd.1 + quantumRelEntropy hρ_pd.1 hρ0_pd.1) =
        (β / 2) * ((gibbsState K0 β * T.W).trace.re - (gibbsState H β * T.W).trace.re) := by
      rw [hD1, hD2, hlog_inv, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]; ring
    have hmin_le_avg : min (quantumRelEntropy hρ0_pd.1 hρ_pd.1) (quantumRelEntropy hρ_pd.1 hρ0_pd.1) ≤
        (1 / 2 : ℝ) * (quantumRelEntropy hρ0_pd.1 hρ_pd.1 + quantumRelEntropy hρ_pd.1 hρ0_pd.1) := by
      linarith [min_le_left (quantumRelEntropy hρ0_pd.1 hρ_pd.1) (quantumRelEntropy hρ_pd.1 hρ0_pd.1),
                min_le_right (quantumRelEntropy hρ0_pd.1 hρ_pd.1) (quantumRelEntropy hρ_pd.1 hρ0_pd.1)]
    have hmax := trace_posSemidef_mul_le_maxEig hρ0_pd.posSemidef hρ0_tr T.hW
    have hmin := minEig_le_trace_posSemidef_mul hρ_pd.posSemidef hρ_tr T.hW
    have hwidth : (gibbsState K0 β * T.W).trace.re - (gibbsState H β * T.W).trace.re ≤ spectralWidth T.hW := by
      unfold spectralWidth; linarith
    calc purifiedMinEntropy H β
        ≤ _ := hSinf_le
      _ ≤ _ := haff
      _ ≤ _ := hmin_le_avg
      _ = (β / 2) * ((gibbsState K0 β * T.W).trace.re - (gibbsState H β * T.W).trace.re) := havg
      _ ≤ (β / 2) * spectralWidth T.hW := mul_le_mul_of_nonneg_left hwidth (by linarith)
  by_cases hβ0 : β = 0
  · subst hβ0; simp only [zero_div, zero_mul]
    have := htriple (DecompTriple.trivial hH); simpa using this
  have hβp : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
  have hle : purifiedMinEntropy H β / (β / 2) ≤ deltaLambda H :=
    le_csInf (deltaLambda_nonempty hH) (by
      rintro _ ⟨T, rfl⟩
      rw [div_le_iff₀ (by linarith)]
      linarith [htriple T])
  rwa [div_le_iff₀ (by linarith), mul_comm] at hle

/-- **Theorem 2 for `1 < α < ∞`** (`thm:isit_spectral`, `thm_spectral`):
    `S_α(Ψ_β; L L̄) ≤ (α · β / (2 · (α - 1))) · Δ_λ(H; L | R)`. -/
theorem thm_spectral {H : Matrix (IL × IR) (IL × IR) ℂ}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 ≤ β) {α : ℝ} (hα : 1 < α) :
    purifiedRenyi H β α ≤ (α * β / (2 * (α - 1))) * deltaLambda H := by
  have h1 := purifiedRenyi_le_minEntropy_scaled hH β hα
  have h2 := thm_spectral_inf hH hβ
  have hpos : 0 < α / (α - 1) := div_pos (by linarith) (sub_pos.mpr hα)
  calc purifiedRenyi H β α
      ≤ (α / (α - 1)) * purifiedMinEntropy H β := h1
    _ ≤ (α / (α - 1)) * ((β / 2) * deltaLambda H) := mul_le_mul_of_nonneg_left h2 hpos.le
    _ = (α * β / (2 * (α - 1))) * deltaLambda H := by field_simp [show α - 1 ≠ 0 by linarith]; ring

/-- Norm-only comparison: for `α ≥ 2`, the spectral-width bound is at least as tight as
    `β · (‖W‖_{π,∞} + ‖W‖_∞)`. -/
theorem spectral_le_norm_only {H : Matrix (IL × IR) (IL × IR) ℂ}
    {β : ℝ} (hβ : 0 ≤ β) {α : ℝ} (hα : 2 ≤ α) (T : DecompTriple H) :
    (α * β / (2 * (α - 1))) * deltaLambda H ≤ β * (projCrossNormInf T.W + opNorm T.W) := by
  have hdl : deltaLambda H ≤ 2 * opNorm T.W :=
    (deltaLambda_le_triple T).trans (spectralWidth_le_two_opNorm T.hW)
  have hcoeff : α / (α - 1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hnorm : 2 * opNorm T.W ≤ projCrossNormInf T.W + opNorm T.W := by
    linarith [opNorm_le_projCrossNormInf T.W]
  have h1 : (α * β / (2 * (α - 1))) * deltaLambda H ≤ (α / (α - 1)) * (β * opNorm T.W) := by
    have hα1 : 0 < α - 1 := by linarith
    calc (α * β / (2 * (α - 1))) * deltaLambda H
        = (α / (2 * (α - 1))) * β * deltaLambda H := by ring
      _ ≤ (α / (2 * (α - 1))) * β * (2 * opNorm T.W) :=
            mul_le_mul_of_nonneg_left hdl (mul_nonneg (div_nonneg (by linarith) (by linarith)) hβ)
      _ = (α / (α - 1)) * (β * opNorm T.W) := by field_simp [hα1.ne']; ring
  calc (α * β / (2 * (α - 1))) * deltaLambda H
      ≤ (α / (α - 1)) * (β * opNorm T.W) := h1
    _ ≤ 2 * (β * opNorm T.W) := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hβ (opNorm_nonneg _))
    _ = β * (2 * opNorm T.W) := by ring
    _ ≤ β * (projCrossNormInf T.W + opNorm T.W) := mul_le_mul_of_nonneg_left hnorm hβ

end DeltaLambda

/-! ### 3. Pauli Matrices and Proposition 1 (`prop:isit_nondom`) -/

section PauliAndProp1

/-- Pauli-X matrix `[[0, 1], [1, 0]]`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli-Y matrix `[[0, -i], [i, 0]]`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli-Z matrix `[[1, 0], [0, -1]]`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

lemma pauliX_isHermitian : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]

lemma pauliY_isHermitian : pauliY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.conjTranspose_apply]

lemma pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

lemma pauliX_sq : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliY_sq : pauliY * pauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliX_opNorm : opNorm pauliX = 1 := by
  have hle : opNorm pauliX ≤ 1 := opNorm_le_of_mulVec _ zero_le_one fun x => by
    rw [one_mul]
    have : ‖Matrix.toEuclideanLin pauliX x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [euclidean_norm_sq, euclidean_norm_sq]
      simp [Fin.sum_univ_two, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, pauliX]; ring
    nlinarith [norm_nonneg (Matrix.toEuclideanLin pauliX x), norm_nonneg x]
  have hge : 1 ≤ opNorm pauliX := by
    let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.equiv 2 _ |>.symm (fun i => if i = 0 then 1 else 0)
    have h1 : ‖e0‖ = 1 := by
      have : ‖e0‖ ^ 2 = 1 := by rw [euclidean_norm_sq]; simp [e0]
      nlinarith [norm_nonneg e0]
    have h2 : ‖Matrix.toEuclideanLin pauliX e0‖ = 1 := by
      have : ‖Matrix.toEuclideanLin pauliX e0‖ ^ 2 = 1 := by
        rw [euclidean_norm_sq]
        simp [Fin.sum_univ_two, e0, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, pauliX]
      nlinarith [norm_nonneg (Matrix.toEuclideanLin pauliX e0)]
    have := opNorm_mulVec_le pauliX e0
    rwa [h1, h2, mul_one] at this
  exact le_antisymm hle hge

lemma pauliY_opNorm : opNorm pauliY = 1 := by
  have hle : opNorm pauliY ≤ 1 := opNorm_le_of_mulVec _ zero_le_one fun x => by
    rw [one_mul]
    have : ‖Matrix.toEuclideanLin pauliY x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [euclidean_norm_sq, euclidean_norm_sq]
      simp [Fin.sum_univ_two, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, pauliY]; ring
    nlinarith [norm_nonneg (Matrix.toEuclideanLin pauliY x), norm_nonneg x]
  have hge : 1 ≤ opNorm pauliY := by
    let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.equiv 2 _ |>.symm (fun i => if i = 0 then 1 else 0)
    have h1 : ‖e0‖ = 1 := by
      have : ‖e0‖ ^ 2 = 1 := by rw [euclidean_norm_sq]; simp [e0]
      nlinarith [norm_nonneg e0]
    have h2 : ‖Matrix.toEuclideanLin pauliY e0‖ = 1 := by
      have : ‖Matrix.toEuclideanLin pauliY e0‖ ^ 2 = 1 := by
        rw [euclidean_norm_sq]
        simp [Fin.sum_univ_two, e0, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, pauliY]
      nlinarith [norm_nonneg (Matrix.toEuclideanLin pauliY e0)]
    have := opNorm_mulVec_le pauliY e0
    rwa [h1, h2, mul_one] at this
  exact le_antisymm hle hge

lemma pauliZ_opNorm : opNorm pauliZ = 1 := by
  have hle : opNorm pauliZ ≤ 1 := opNorm_le_of_mulVec _ zero_le_one fun x => by
    rw [one_mul]
    have : ‖Matrix.toEuclideanLin pauliZ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [euclidean_norm_sq, euclidean_norm_sq]
      simp [Fin.sum_univ_two, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, pauliZ]
    nlinarith [norm_nonneg (Matrix.toEuclideanLin pauliZ x), norm_nonneg x]
  have hge : 1 ≤ opNorm pauliZ := by
    let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.equiv 2 _ |>.symm (fun i => if i = 0 then 1 else 0)
    have h1 : ‖e0‖ = 1 := by
      have : ‖e0‖ ^ 2 = 1 := by rw [euclidean_norm_sq]; simp [e0]
      nlinarith [norm_nonneg e0]
    have h2 : ‖Matrix.toEuclideanLin pauliZ e0‖ = 1 := by
      have : ‖Matrix.toEuclideanLin pauliZ e0‖ ^ 2 = 1 := by
        rw [euclidean_norm_sq]
        simp [Fin.sum_univ_two, e0, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, pauliZ]
      nlinarith [norm_nonneg (Matrix.toEuclideanLin pauliZ e0)]
    have := opNorm_mulVec_le pauliZ e0
    rwa [h1, h2, mul_one] at this
  exact le_antisymm hle hge

lemma swap2_eq_pauli :
    swap2 = ((1 / 2 : ℝ) : ℂ) •
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 + pauliX ⊗ₖ pauliX + pauliY ⊗ₖ pauliY + pauliZ ⊗ₖ pauliZ) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  change swap2 (i, j) (k, l) =
    ((1 / 2 : ℝ) : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) i k * (1 : Matrix (Fin 2) (Fin 2) ℂ) j l +
      pauliX i k * pauliX j l + pauliY i k * pauliY j l + pauliZ i k * pauliZ j l)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [swap2, pauliX, pauliY, pauliZ, Matrix.one_apply] <;> norm_num

/-- Helper: trace of `swap2 * (A ⊗ₖ B)` equals `Tr(A * B)`. -/
lemma trace_swap2_mul_kronecker (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (swap2 * (A ⊗ₖ B)).trace = (A * B).trace := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    swap2, Matrix.kroneckerMap_apply]
  ring

/-- Helper: exact `Z_β` of `η • (X ⊗ X)` is `4 cosh(β η)`. -/
lemma Z_beta_ising2 (η β : ℝ) :
    Z_beta ((η : ℂ) • (pauliX ⊗ₖ pauliX)) β = 4 * Real.cosh (β * η) := by
  have hsq : (pauliX ⊗ₖ pauliX) * (pauliX ⊗ₖ pauliX) = 1 := by
    rw [← Matrix.mul_kronecker_mul, pauliX_sq, Matrix.one_kronecker_one]
  have htr1 : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).trace = 4 := by
    simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]
  have htrXX : (pauliX ⊗ₖ pauliX).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, pauliX]
  -- `e^{-β η (X⊗X)} = cosh(β η) I - sinh(β η) (X⊗X)`.
  let XX := pauliX ⊗ₖ pauliX
  let Pp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 + XX)
  let Pm : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 - XX)
  have hsum : Pp + Pm = 1 := by ext i j; simp [Pp, Pm]; ring
  have hsub : Pp - Pm = XX := by ext i j; simp [Pp, Pm]; ring
  have hpp : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul,
      Matrix.mul_one, hsq, smul_smul]; ext i j; simp; ring
  have hmm : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, Matrix.one_mul,
      Matrix.mul_one, hsq, smul_smul]; ext i j; simp; ring
  have hpm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub, Matrix.one_mul,
      Matrix.mul_one, hsq, smul_smul]; ext i j; simp; ring
  have hmp : Pm * Pp = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_add, Matrix.one_mul,
      Matrix.mul_one, hsq, smul_smul]; ext i j; simp; ring
  have hpow : ∀ n : ℕ, (((-β * η : ℝ) : ℂ) • (Pp - Pm)) ^ n =
      ((-β * η : ℝ) : ℂ) ^ n • Pp + ((β * η : ℝ) : ℂ) ^ n • Pm := by
    intro n
    induction n with
    | zero => simp [hsum]
    | succ n ih =>
      have hL : (Pp - Pm) * Pp = Pp := by rw [sub_mul, hpp, hmp, sub_zero]
      have hR : (Pp - Pm) * Pm = -Pm := by rw [sub_mul, hpm, hmm, zero_sub]
      rw [pow_succ', ih, Matrix.smul_mul, mul_add,
        Matrix.mul_smul (Pp - Pm) (((-β * η : ℝ) : ℂ) ^ n) Pp,
        Matrix.mul_smul (Pp - Pm) (((β * η : ℝ) : ℂ) ^ n) Pm, hL, hR]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, pow_succ']
      push_cast; ring
  letI : SeminormedRing (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
  have hser := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-β : ℂ) • ((η : ℂ) • XX))
  have hs1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-β * η : ℝ) : ℂ)).smul_const Pp
  have hs2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((β * η : ℝ) : ℂ)).smul_const Pm
  have hcomb : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • ((-β : ℂ) • ((η : ℂ) • XX)) ^ n)
      (NormedSpace.exp ℂ ((-β * η : ℝ) : ℂ) • Pp + NormedSpace.exp ℂ ((β * η : ℝ) : ℂ) • Pm) := by
    refine (hs1.add hs2).congr_fun fun n => ?_
    have he : ((-β : ℂ) • ((η : ℂ) • XX)) = ((-β * η : ℝ) : ℂ) • (Pp - Pm) := by
      rw [hsub]; ext i j; simp; ring
    rw [he, hpow n, smul_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hexp := hser.unique hcomb
  have htp : Pp.trace = 2 := by
    simp only [Pp, Matrix.trace_smul, Matrix.trace_add, htr1, htrXX, add_zero, smul_eq_mul]; norm_num
  have htm : Pm.trace = 2 := by
    simp only [Pm, Matrix.trace_smul, Matrix.trace_sub, htr1, htrXX, sub_zero, smul_eq_mul]; norm_num
  unfold Z_beta boltzmannOp
  rw [hexp, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
    Matrix.trace_add,
    Matrix.trace_smul ((Real.exp (-β * η) : ℝ) : ℂ) Pp,
    Matrix.trace_smul ((Real.exp (β * η) : ℝ) : ℂ) Pm,
    htp, htm]
  simp only [smul_eq_mul, Real.cosh_eq]
  rw [Complex.add_re, Complex.mul_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
    show ((2 : ℂ).re) = 2 by norm_num, show ((2 : ℂ).im) = 0 by norm_num,
    show -β * η = -(β * η) by ring]
  ring

/-- Exact crossover function `α_0(x) = C(x) / (C(x) - x)` for Proposition 1 item 2. -/
noncomputable def prop1Alpha0 (x : ℝ) : ℝ :=
  let c := 2 * x - Real.log (Real.cosh x + (1 / 2 : ℝ) * Real.sinh x)
  c / (c - x)

private lemma prop1Alpha0_tendsto_three :
    Filter.Tendsto prop1Alpha0 (nhdsWithin 0 (Set.Ioi 0)) (nhds 3) := by
  have hfrac : Filter.Tendsto (fun u : ℝ => -Real.log ((3 + Real.exp (-2 * u)) / 4) / u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2 : ℝ)) := by
    have hd : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (-2) 0 := by
      have h1 : HasDerivAt (fun u : ℝ => -2 * u) (-2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2)
      have h2 := h1.exp
      have heq : Real.exp (-2 * (0 : ℝ)) * (-2) = -2 := by norm_num
      rwa [heq] at h2
    have hslope : Filter.Tendsto (fun u : ℝ => (Real.exp (-2 * u) - 1) / u)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2)) := by
      have h0 := hd.tendsto_slope_zero_right
      refine h0.congr fun u => ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    have hlo : Filter.Tendsto (fun u : ℝ => (1 - Real.exp (-2 * u)) / (4 * u))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2 : ℝ)) := by
      have hsc : Filter.Tendsto (fun u : ℝ => -(1 / 4 : ℝ) * ((Real.exp (-2 * u) - 1) / u))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 4 : ℝ) * (-2))) := hslope.const_mul (-(1 / 4 : ℝ))
      have heq : (-(1 / 4 : ℝ) * (-2)) = (1 / 2 : ℝ) := by norm_num
      rw [heq] at hsc
      exact hsc.congr fun u => by ring
    have hhi : Filter.Tendsto (fun u : ℝ => (1 - Real.exp (-2 * u)) / ((3 + Real.exp (-2 * u)) * u))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2 : ℝ)) := by
      have hneg : Filter.Tendsto (fun u : ℝ => (1 - Real.exp (-2 * u)) / u)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
        have h0 := hslope.neg
        have heq : -(-2 : ℝ) = 2 := by norm_num
        rw [heq] at h0
        exact h0.congr fun u => by ring
      have hden : Filter.Tendsto (fun u : ℝ => 3 + Real.exp (-2 * u))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 4) := by
        have hc : Continuous (fun u : ℝ => 3 + Real.exp (-2 * u)) := by fun_prop
        have h0 : Filter.Tendsto (fun u : ℝ => 3 + Real.exp (-2 * u)) (nhds 0) (nhds (3 + Real.exp (-2 * 0))) :=
          hc.continuousAt.tendsto
        have heq : 3 + Real.exp (-2 * (0 : ℝ)) = 4 := by norm_num
        rw [heq] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      have hq := hneg.div hden (by norm_num : (4 : ℝ) ≠ 0)
      have heq : (2 : ℝ) / 4 = 1 / 2 := by norm_num
      rw [heq] at hq
      exact hq.congr fun u => by dsimp only [Pi.div_apply]; rw [div_div, mul_comm u]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      set t := (3 + Real.exp (-2 * u)) / 4
      have ht : 0 < t := by positivity
      have hlog := Real.log_le_sub_one_of_pos ht
      have : (1 - Real.exp (-2 * u)) / (4 * u) = (1 - t) / u := by simp [t]; ring
      rw [this]; exact div_le_div_of_nonneg_right (by linarith) hu.le
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      set t := (3 + Real.exp (-2 * u)) / 4
      have ht : 0 < t := by positivity
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
      rw [Real.log_inv] at hlog
      have htne : (3 + Real.exp (-2 * u)) ≠ 0 := by positivity
      have : (1 - Real.exp (-2 * u)) / ((3 + Real.exp (-2 * u)) * u) = (t⁻¹ - 1) / u := by
        simp [t]; field_simp [htne, hu.ne']; ring
      rw [this]; exact div_le_div_of_nonneg_right hlog hu.le
  have hinv := hfrac.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hadd := hinv.const_add 1
  have hlim_eq : (1 : ℝ) + (1 / 2 : ℝ)⁻¹ = 3 := by norm_num
  rw [hlim_eq] at hadd
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  unfold prop1Alpha0; dsimp only
  have hch_u : Real.cosh u + (1 / 2 : ℝ) * Real.sinh u = (3 + Real.exp (-2 * u)) / 4 * Real.exp u := by
    rw [Real.cosh_eq, Real.sinh_eq]
    have : Real.exp (-2 * u) * Real.exp u = Real.exp (-u) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have hsub_u : (2 * u - Real.log (Real.cosh u + (1 / 2 : ℝ) * Real.sinh u)) - u =
      -Real.log ((3 + Real.exp (-2 * u)) / 4) := by
    rw [hch_u, Real.log_mul (by positivity) (Real.exp_pos u).ne', Real.log_exp]; ring
  have hden_pos : 0 < -Real.log ((3 + Real.exp (-2 * u)) / 4) := by
    have : (3 + Real.exp (-2 * u)) / 4 < 1 := by
      have := Real.exp_lt_one_iff.mpr (by linarith : -2 * u < 0); linarith
    linarith [Real.log_neg (by positivity) this]
  set L := -Real.log ((3 + Real.exp (-2 * u)) / 4)
  have hL : L ≠ 0 := hden_pos.ne'
  rw [hsub_u]
  have hnum : 2 * u - Real.log (Real.cosh u + (1 / 2 : ℝ) * Real.sinh u) = u + L := by
    dsimp only [L]; linarith
  rw [hnum]
  field_simp [hL, hu.ne']; ring

private lemma htr1_fin2 : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).trace = 4 := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma hZ0_fin2 (β : ℝ) : Z_beta (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) β = 4 := by
  unfold Z_beta boltzmannOp; rw [neg_smul, smul_zero, neg_zero, NormedSpace.exp_zero, htr1_fin2]; norm_num

private lemma htr_K0_mul_fin2 (KL KR : Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hL : ∀ i j, ∑ k : Fin 2, M (i, k) (j, k) = 0)
    (hR : ∀ i j, ∑ k : Fin 2, M (k, i) (k, j) = 0) :
    (M * decoupledOp KL KR).trace = 0 := by
  have hL' : ∀ i a : Fin 2, M (i, 0) (a, 0) + M (i, 1) (a, 1) = 0 := fun i a => by
    simpa [Fin.sum_univ_two] using hL i a
  have hR' : ∀ j b : Fin 2, M (0, j) (0, b) + M (1, j) (1, b) = 0 := fun j b => by
    simpa [Fin.sum_univ_two] using hR j b
  simp only [decoupledOp, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  linear_combination
    KL 0 0 * hL' 0 0 + KL 0 1 * hL' 1 0 + KL 1 0 * hL' 0 1 + KL 1 1 * hL' 1 1 +
    KR 0 0 * hR' 0 0 + KR 0 1 * hR' 1 0 + KR 1 0 * hR' 0 1 + KR 1 1 * hR' 1 1

private lemma prop_nondom_ising {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    let H_ising := (η : ℂ) • (pauliX ⊗ₖ pauliX)
    sepCost H_ising β < (β / 2) * deltaLambda H_ising ∧
    (β / 2) * deltaLambda H_ising = β * η ∧
    sepCost H_ising β < Real.log 2 ∧
    ∀ α : ℝ, 1 < α → sepCost H_ising β < (α * β / (2 * (α - 1))) * deltaLambda H_ising := by
  set H_ising := (η : ℂ) • (pauliX ⊗ₖ pauliX)
  have hHi : H_ising.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, conjTranspose_kronecker',
      pauliX_isHermitian.eq]; simp [H_ising]
  have hXX_pi : projCrossNormInf (pauliX ⊗ₖ pauliX) ≤ 1 := by
    refine (projCrossNormInf_kronecker_le pauliX pauliX).trans ?_
    rw [pauliX_opNorm, mul_one]
  have hC_le : sepCost H_ising β ≤ β * η - Real.log (Real.cosh (β * η)) := by
    refine (sepCost_le_obj hHi hβ.le (DecompTriple.trivial hHi)).trans ?_
    unfold sepCostObj DecompTriple.trivial
    rw [show decoupledOp (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 = 0 by
      simp [decoupledOp, Matrix.zero_kronecker, Matrix.kronecker_zero]]
    rw [hZ0_fin2 β, Z_beta_ising2 η β]
    have hdiv : 4 / (4 * Real.cosh (β * η)) = (Real.cosh (β * η))⁻¹ := by
      have hc : Real.cosh (β * η) ≠ 0 := (Real.cosh_pos _).ne'; field_simp [hc]
    rw [hdiv, Real.log_inv]
    have hW_pi : projCrossNormInf H_ising ≤ η := by
      have h1 := projCrossNormInf_real_smul_le η (pauliX ⊗ₖ pauliX)
      rw [abs_of_pos hη] at h1
      exact h1.trans (mul_le_of_le_one_right hη.le hXX_pi)
    dsimp only
    linarith [mul_le_mul_of_nonneg_left hW_pi hβ.le]
  have hcosh_gt_1 : 1 < Real.cosh (β * η) := by
    have hx : 0 < β * η := mul_pos hβ hη
    rw [Real.cosh_eq]
    have hgt1 : 1 < Real.exp (β * η) := Real.one_lt_exp_iff.mpr hx
    have hmul1 : Real.exp (β * η) * Real.exp (-(β * η)) = 1 := by
      rw [← Real.exp_add]; simp
    have hsq : 0 < (Real.exp (β * η) - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hgt1.ne')
    nlinarith [Real.exp_pos (β * η), Real.exp_pos (-(β * η))]
  have hcosh_gt_half : Real.exp (β * η) / 2 < Real.cosh (β * η) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(β * η))]
  have hC_lt_bn : sepCost H_ising β < β * η := by
    have hlp : 0 < Real.log (Real.cosh (β * η)) := Real.log_pos hcosh_gt_1
    linarith
  have hC_lt_log2 : sepCost H_ising β < Real.log 2 := by
    have hlog := Real.log_lt_log (by positivity) hcosh_gt_half
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog
    linarith
  have hdl_eq : deltaLambda H_ising = 2 * η := by
    apply le_antisymm
    · refine (deltaLambda_le_triple (DecompTriple.trivial hHi)).trans ?_
      refine (spectralWidth_le_two_opNorm hHi).trans ?_
      have hXX_op : opNorm (pauliX ⊗ₖ pauliX) ≤ 1 :=
        (opNorm_kronecker_le pauliX pauliX).trans (by rw [pauliX_opNorm, mul_one])
      have hop : opNorm H_ising ≤ η := by
        rw [show H_ising = ((η : ℝ) : ℂ) • (pauliX ⊗ₖ pauliX) from rfl,
          opNorm_real_smul, abs_of_pos hη]
        exact mul_le_of_le_one_right hη.le hXX_op
      linarith
    · refine le_csInf (deltaLambda_nonempty hHi) ?_
      rintro _ ⟨T, rfl⟩
      let τp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ((1 / 4 : ℝ) : ℂ) • (1 + pauliX ⊗ₖ pauliX)
      let τm : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ((1 / 4 : ℝ) : ℂ) • (1 - pauliX ⊗ₖ pauliX)
      have hXX_sq : (pauliX ⊗ₖ pauliX) * (pauliX ⊗ₖ pauliX) = 1 := by
        rw [← Matrix.mul_kronecker_mul, pauliX_sq, Matrix.one_kronecker_one]
      have hh : (pauliX ⊗ₖ pauliX)ᴴ = pauliX ⊗ₖ pauliX := by
        rw [conjTranspose_kronecker', pauliX_isHermitian.eq]
      have hr8 : (1 / Real.sqrt 8) * (1 / Real.sqrt 8) * 2 = (1 / 4 : ℝ) := by
        have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
        field_simp [show Real.sqrt 8 ≠ 0 by positivity]; linarith
      have htp_psd : τp.PosSemidef := by
        have hsq : τp = (((1 / Real.sqrt 8 : ℝ) : ℂ) • (1 + pauliX ⊗ₖ pauliX))ᴴ *
            (((1 / Real.sqrt 8 : ℝ) : ℂ) • (1 + pauliX ⊗ₖ pauliX)) := by
          simp only [τp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
            Matrix.conjTranspose_one, hh, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hXX_sq]
          ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
            Complex.star_def, Complex.conj_ofReal]
          calc ((1 / 4 : ℝ) : ℂ) * ((1 : Matrix _ _ ℂ) i j + (pauliX ⊗ₖ pauliX) i j)
              = (((1 / Real.sqrt 8) * (1 / Real.sqrt 8) * 2 : ℝ) : ℂ) *
                  ((1 : Matrix _ _ ℂ) i j + (pauliX ⊗ₖ pauliX) i j) := by rw [hr8]
            _ = _ := by push_cast; ring
        rw [hsq]; exact Matrix.posSemidef_conjTranspose_mul_self _
      have htm_psd : τm.PosSemidef := by
        have hsq : τm = (((1 / Real.sqrt 8 : ℝ) : ℂ) • (1 - pauliX ⊗ₖ pauliX))ᴴ *
            (((1 / Real.sqrt 8 : ℝ) : ℂ) • (1 - pauliX ⊗ₖ pauliX)) := by
          simp only [τm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
            Matrix.conjTranspose_one, hh, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hXX_sq]
          ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
            Complex.star_def, Complex.conj_ofReal]
          calc ((1 / 4 : ℝ) : ℂ) * ((1 : Matrix _ _ ℂ) i j - (pauliX ⊗ₖ pauliX) i j)
              = (((1 / Real.sqrt 8) * (1 / Real.sqrt 8) * 2 : ℝ) : ℂ) *
                  ((1 : Matrix _ _ ℂ) i j - (pauliX ⊗ₖ pauliX) i j) := by rw [hr8]
            _ = _ := by push_cast; ring
        rw [hsq]; exact Matrix.posSemidef_conjTranspose_mul_self _
      have htrXX : (pauliX ⊗ₖ pauliX).trace = 0 := by
        simp [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, pauliX]
      have htp_tr : τp.trace = 1 := by
        simp only [τp, Matrix.trace_smul, Matrix.trace_add, htr1_fin2, htrXX, add_zero, smul_eq_mul]; norm_num
      have htm_tr : τm.trace = 1 := by
        simp only [τm, Matrix.trace_smul, Matrix.trace_sub, htr1_fin2, htrXX, sub_zero, smul_eq_mul]; norm_num
      have hdiff_K0 : ((τp - τm) * decoupledOp T.KL T.KR).trace = 0 := by
        refine htr_K0_mul_fin2 T.KL T.KR (τp - τm) ?_ ?_
        · intro i j; fin_cases i <;> fin_cases j <;>
            norm_num [τp, τm, pauliX, Matrix.kroneckerMap_apply, Fin.sum_univ_two]
        · intro i j; fin_cases i <;> fin_cases j <;>
            norm_num [τp, τm, pauliX, Matrix.kroneckerMap_apply, Fin.sum_univ_two]
      have hdiff_H : ((τp - τm) * H_ising).trace.re = 2 * η := by
        have : τp - τm = ((1 / 2 : ℝ) : ℂ) • (pauliX ⊗ₖ pauliX) := by ext i j; simp [τp, τm]; ring
        rw [this, show H_ising = (η : ℂ) • (pauliX ⊗ₖ pauliX) from rfl,
          Matrix.smul_mul, Matrix.mul_smul, hXX_sq, Matrix.trace_smul, Matrix.trace_smul, htr1_fin2]
        simp [smul_eq_mul]; ring
      have hW_tr : (τp * T.W).trace.re - (τm * T.W).trace.re = 2 * η := by
        have heq : T.W = H_ising - decoupledOp T.KL T.KR := by
          have hT := T.eq_sum
          calc T.W = (decoupledOp T.KL T.KR + T.W) - decoupledOp T.KL T.KR := by abel
            _ = H_ising - decoupledOp T.KL T.KR := by rw [hT]
        rw [heq, ← Complex.sub_re, ← Matrix.trace_sub, ← sub_mul, mul_sub, Matrix.trace_sub,
          hdiff_K0, sub_zero, hdiff_H]
      have h1 := trace_posSemidef_mul_le_maxEig htp_psd htp_tr T.hW
      have h2 := minEig_le_trace_posSemidef_mul htm_psd htm_tr T.hW
      unfold spectralWidth; linarith
  refine ⟨by rw [hdl_eq]; linarith, by rw [hdl_eq]; ring, hC_lt_log2, fun α hα => ?_⟩
  rw [hdl_eq]
  have hgt : 1 < α / (α - 1) := (one_lt_div (sub_pos.mpr hα)).mpr (by linarith)
  have hrew : (α * β / (2 * (α - 1))) * (2 * η) = (α / (α - 1)) * (β * η) := by
    field_simp [show α - 1 ≠ 0 by linarith]; ring
  have hlt : β * η < (α * β / (2 * (α - 1))) * (2 * η) := by
    rw [hrew]; nlinarith [mul_pos hβ hη]
  linarith

set_option maxHeartbeats 400000 in
private lemma prop_nondom_swap {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    let H_swap := (-η : ℝ) • swap2
    (β / 2) * deltaLambda H_swap = β * η ∧
    β * η < sepCost H_swap β ∧
    sepCost H_swap β = 2 * β * η - Real.log (Real.cosh (β * η) + (1 / 2 : ℝ) * Real.sinh (β * η)) ∧
    3 < prop1Alpha0 (β * η) ∧
    Filter.Tendsto prop1Alpha0 (nhdsWithin 0 (Set.Ioi 0)) (nhds 3) ∧
    ∀ α : ℝ, prop1Alpha0 (β * η) < α → (α * β / (2 * (α - 1))) * deltaLambda H_swap < sepCost H_swap β := by
  set H_swap := (-η : ℝ) • swap2
  have hHs : H_swap.IsHermitian := by
    change (((-η : ℝ) : ℂ) • swap2).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, swap2_isHermitian.eq]; simp
  have hdl_eq : deltaLambda H_swap = 2 * η := by
    apply le_antisymm
    · refine (deltaLambda_le_triple (DecompTriple.trivial hHs)).trans ?_
      refine (spectralWidth_le_two_opNorm hHs).trans ?_
      have hop : opNorm H_swap = η := by
        change opNorm (((-η : ℝ) : ℂ) • swap2) = η
        rw [opNorm_real_smul, abs_neg, abs_of_pos hη, swap2_opNorm, mul_one]
      linarith
    · refine le_csInf (deltaLambda_nonempty hHs) ?_
      rintro _ ⟨T, rfl⟩
      let σp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ((1 / 6 : ℝ) : ℂ) • (1 + swap2)
      let σm : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 - swap2)
      have hsp_psd : σp.PosSemidef := by
        have hr12 : (1 / Real.sqrt 12) * (1 / Real.sqrt 12) * 2 = (1 / 6 : ℝ) := by
          have h12 : Real.sqrt 12 * Real.sqrt 12 = 12 := Real.mul_self_sqrt (by norm_num)
          field_simp [show Real.sqrt 12 ≠ 0 by positivity]; linarith
        have hsq : σp = (((1 / Real.sqrt 12 : ℝ) : ℂ) • (1 + swap2))ᴴ *
            (((1 / Real.sqrt 12 : ℝ) : ℂ) • (1 + swap2)) := by
          simp only [σp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
            Matrix.conjTranspose_one, swap2_isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, swap2_sq]
          ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
            Complex.star_def, Complex.conj_ofReal]
          calc ((1 / 6 : ℝ) : ℂ) * ((1 : Matrix _ _ ℂ) i j + swap2 i j)
              = (((1 / Real.sqrt 12) * (1 / Real.sqrt 12) * 2 : ℝ) : ℂ) *
                  ((1 : Matrix _ _ ℂ) i j + swap2 i j) := by rw [hr12]
            _ = _ := by push_cast; ring
        rw [hsq]; exact Matrix.posSemidef_conjTranspose_mul_self _
      have hsm_psd : σm.PosSemidef := by
        have hsq : σm = (((1 / 2 : ℝ) : ℂ) • (1 - swap2))ᴴ *
            (((1 / 2 : ℝ) : ℂ) • (1 - swap2)) := by
          simp only [σm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
            Matrix.conjTranspose_one, swap2_isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, swap2_sq]
          ext i j; simp; ring
        rw [hsq]; exact Matrix.posSemidef_conjTranspose_mul_self _
      have htrS : swap2.trace = 2 := by
        simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, swap2]; norm_num
      have hsp_tr : σp.trace = 1 := by
        simp only [σp, Matrix.trace_smul, Matrix.trace_add, htr1_fin2, htrS, smul_eq_mul]; norm_num
      have hsm_tr : σm.trace = 1 := by
        simp only [σm, Matrix.trace_smul, Matrix.trace_sub, htr1_fin2, htrS, smul_eq_mul]; norm_num
      have hdiff_K0 : ((σm - σp) * decoupledOp T.KL T.KR).trace = 0 := by
        refine htr_K0_mul_fin2 T.KL T.KR (σm - σp) ?_ ?_
        · intro i j; fin_cases i <;> fin_cases j <;>
            norm_num [σp, σm, swap2, Fin.sum_univ_two]
        · intro i j; fin_cases i <;> fin_cases j <;>
            norm_num [σp, σm, swap2, Fin.sum_univ_two]
      have hdiff_H : ((σm - σp) * H_swap).trace.re = 2 * η := by
        have hsub : σm - σp = ((1 / 3 : ℝ) : ℂ) • 1 - ((2 / 3 : ℝ) : ℂ) • swap2 := by
          ext i j; simp [σp, σm]; ring
        rw [hsub, show H_swap = ((-η : ℝ) : ℂ) • swap2 from rfl,
          sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.one_mul, swap2_sq, Matrix.trace_smul, Matrix.trace_smul,
          Matrix.trace_smul, Matrix.trace_smul, htr1_fin2, htrS]
        simp [smul_eq_mul]; ring
      have hW_tr : (σm * T.W).trace.re - (σp * T.W).trace.re = 2 * η := by
        have heq : T.W = H_swap - decoupledOp T.KL T.KR := by
          have hT := T.eq_sum
          calc T.W = (decoupledOp T.KL T.KR + T.W) - decoupledOp T.KL T.KR := by abel
            _ = H_swap - decoupledOp T.KL T.KR := by rw [hT]
        rw [heq, ← Complex.sub_re, ← Matrix.trace_sub, ← sub_mul, mul_sub, Matrix.trace_sub,
          hdiff_K0, sub_zero, hdiff_H]
      have h1 := trace_posSemidef_mul_le_maxEig hsm_psd hsm_tr T.hW
      have h2 := minEig_le_trace_posSemidef_mul hsp_psd hsp_tr T.hW
      unfold spectralWidth; linarith
  -- Exact `sepCost H_swap β = 2 β η - log (cosh (β η) + (1/2) sinh (β η))`.
  have hZ_swap := Z_beta_neg_swap2 η β
  have hZ_eq4 : Z_beta H_swap β = 4 * (Real.cosh (β * η) + (1 / 2 : ℝ) * Real.sinh (β * η)) := by
    rw [hZ_swap]; ring
  have hg_le : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      |(1 / 2 : ℝ) * (swap2 * M).trace.re| ≤ projCrossNormInf M := by
    intro M
    refine le_projCrossNormInf_of_forall fun D => ?_
    have htr : (swap2 * M).trace = ∑ u : Fin D.q, (D.A u * D.B u).trace := by
      conv_lhs => rw [D.eq_sum]
      rw [Matrix.mul_sum, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun u _ => trace_swap2_mul_kronecker (D.A u) (D.B u)
    have hbd : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
        ‖(A * B).trace‖ ≤ 2 * (opNorm A * opNorm B) := by
      intro A B
      have hsum : ‖(A * B).trace‖ ≤ ∑ i : Fin 2, ‖(A * B) i i‖ := by
        simp only [Matrix.trace, Matrix.diag]; exact norm_sum_le _ _
      have hdiag : ∀ i : Fin 2, ‖(A * B) i i‖ ≤ opNorm A * opNorm B := by
        intro i
        let ei : EuclideanSpace ℂ (Fin 2) := WithLp.equiv 2 _ |>.symm (fun k => if k = i then 1 else 0)
        have he : ‖ei‖ = 1 := by
          have : ‖ei‖ ^ 2 = 1 := by
            rw [euclidean_norm_sq]; fin_cases i <;> simp [ei, Fin.sum_univ_two]
          nlinarith [norm_nonneg ei]
        have h1 : ‖(A * B) i i‖ ≤ ‖Matrix.toEuclideanLin (A * B) ei‖ := by
          have hsq : ‖(A * B) i i‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (A * B) ei‖ ^ 2 := by
            rw [euclidean_norm_sq, complex_norm_sq_eq_normSq]
            have hterm : Complex.normSq ((A * B) i i) =
                Complex.normSq (Matrix.toEuclideanLin (A * B) ei i) := by
              simp [ei, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
            rw [hterm]
            exact Finset.single_le_sum (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
          nlinarith [norm_nonneg ((A * B) i i), norm_nonneg (Matrix.toEuclideanLin (A * B) ei)]
        calc ‖(A * B) i i‖ ≤ ‖Matrix.toEuclideanLin (A * B) ei‖ := h1
          _ ≤ opNorm (A * B) * ‖ei‖ := opNorm_mulVec_le _ _
          _ = opNorm (A * B) := by rw [he, mul_one]
          _ ≤ opNorm A * opNorm B := opNorm_mul_le _ _
      calc ‖(A * B).trace‖ ≤ ∑ _i : Fin 2, opNorm A * opNorm B := hsum.trans (Finset.sum_le_sum fun i _ => hdiag i)
        _ = 2 * (opNorm A * opNorm B) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
    calc |(1 / 2 : ℝ) * (swap2 * M).trace.re|
        = (1 / 2 : ℝ) * |(swap2 * M).trace.re| := by rw [abs_mul, abs_of_pos (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * ‖(swap2 * M).trace‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_re_le_abs _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ u : Fin D.q, ‖(D.A u * D.B u).trace‖ := by
            rw [htr]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ u : Fin D.q, 2 * (opNorm (D.A u) * opNorm (D.B u)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hbd _ _) (by norm_num)
      _ = ∑ u : Fin D.q, opNorm (D.A u) * opNorm (D.B u) := by
            rw [← Finset.mul_sum]; ring
  have hpos_ch : 0 < Real.cosh (β * η) + (1 / 2 : ℝ) * Real.sinh (β * η) := by
    have : Real.cosh (β * η) + (1 / 2 : ℝ) * Real.sinh (β * η) =
        (3 / 4 : ℝ) * Real.exp (β * η) + (1 / 4 : ℝ) * Real.exp (-(β * η)) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [this]; positivity
  have hC_eq : sepCost H_swap β =
      2 * β * η - Real.log (Real.cosh (β * η) + (1 / 2 : ℝ) * Real.sinh (β * η)) := by
    apply le_antisymm
    · refine (sepCost_le_obj hHs hβ.le (DecompTriple.trivial hHs)).trans ?_
      unfold sepCostObj DecompTriple.trivial
      rw [show decoupledOp (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 = 0 by
        simp [decoupledOp, Matrix.zero_kronecker, Matrix.kronecker_zero]]
      rw [hZ0_fin2 β, hZ_eq4]
      have hdiv : 4 / (4 * (Real.cosh (β * η) + (1 / 2 : ℝ) * Real.sinh (β * η))) =
          (Real.cosh (β * η) + (1 / 2 : ℝ) * Real.sinh (β * η))⁻¹ := by
        have h4ne : (4 : ℝ) ≠ 0 := by norm_num
        calc 4 / (4 * (Real.cosh (β * η) + (1 / 2 : ℝ) * Real.sinh (β * η)))
            = (4 * 1) / (4 * (Real.cosh (β * η) + (1 / 2 : ℝ) * Real.sinh (β * η))) := by ring
          _ = 1 / (Real.cosh (β * η) + (1 / 2 : ℝ) * Real.sinh (β * η)) := mul_div_mul_left 1 _ h4ne
          _ = _ := one_div _
      rw [hdiv, Real.log_inv]
      have hS2_pi : projCrossNormInf swap2 ≤ 2 := by
        rw [swap2_eq_pauli]
        have h1 := projCrossNormInf_real_smul_le (1 / 2 : ℝ)
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            pauliX ⊗ₖ pauliX + pauliY ⊗ₖ pauliY + pauliZ ⊗ₖ pauliZ)
        rw [abs_of_pos (by norm_num)] at h1
        have ht1 := projCrossNormInf_add_le
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            pauliX ⊗ₖ pauliX + pauliY ⊗ₖ pauliY)
          (pauliZ ⊗ₖ pauliZ)
        have ht2 := projCrossNormInf_add_le
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            pauliX ⊗ₖ pauliX)
          (pauliY ⊗ₖ pauliY)
        have ht3 := projCrossNormInf_add_le
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (pauliX ⊗ₖ pauliX)
        have hI : projCrossNormInf ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≤ 1 := by
          refine (projCrossNormInf_kronecker_le _ _).trans ?_
          rw [opNorm_one_eq_one, mul_one]
        have hX : projCrossNormInf (pauliX ⊗ₖ pauliX) ≤ 1 := by
          refine (projCrossNormInf_kronecker_le _ _).trans ?_; rw [pauliX_opNorm, mul_one]
        have hY : projCrossNormInf (pauliY ⊗ₖ pauliY) ≤ 1 := by
          refine (projCrossNormInf_kronecker_le _ _).trans ?_; rw [pauliY_opNorm, mul_one]
        have hZ : projCrossNormInf (pauliZ ⊗ₖ pauliZ) ≤ 1 := by
          refine (projCrossNormInf_kronecker_le _ _).trans ?_; rw [pauliZ_opNorm, mul_one]
        linarith
      have hW_pi : projCrossNormInf H_swap ≤ 2 * η := by
        have h1 := projCrossNormInf_real_smul_le (-η) swap2
        rw [abs_neg, abs_of_pos hη] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left hS2_pi hη.le).trans_eq (mul_comm _ _))
      have hβW : β * projCrossNormInf H_swap ≤ 2 * β * η := by
        have := mul_le_mul_of_nonneg_left hW_pi hβ.le
        linarith
      dsimp only
      linarith [hβW]
    · refine le_csInf (sepCost_nonempty hHs β) ?_
      rintro _ ⟨T, rfl⟩
      unfold sepCostObj
      set K0 := decoupledOp T.KL T.KR
      have htr_K0 : (swap2 * K0).trace.re = (1 / 2 : ℝ) * K0.trace.re := by
        simp only [K0, decoupledOp, mul_add, Matrix.trace_add,
          trace_swap2_mul_kronecker, Matrix.mul_one, Matrix.one_mul,
          Matrix.trace_kronecker]
        have htrI : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
          simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
        rw [htrI]
        simp [Complex.add_re, Complex.mul_re]; ring
      have htr_H : (swap2 * H_swap).trace.re = -4 * η := by
        rw [show H_swap = ((-η : ℝ) : ℂ) • swap2 from rfl, Matrix.mul_smul, swap2_sq,
          Matrix.trace_smul, htr1_fin2]
        simp [smul_eq_mul]; ring
      have hg_W : 2 * η + (1 / 4 : ℝ) * K0.trace.re ≤ projCrossNormInf T.W := by
        have heq : T.W = H_swap - K0 := by
          have hT := T.eq_sum
          calc T.W = (K0 + T.W) - K0 := by abel
            _ = H_swap - K0 := by rw [hT]
        have h1 := hg_le T.W
        have h2 : -(1 / 2 : ℝ) * (swap2 * T.W).trace.re = 2 * η + (1 / 4 : ℝ) * K0.trace.re := by
          rw [heq, mul_sub, Matrix.trace_sub, Complex.sub_re, htr_H, htr_K0]; ring
        linarith [neg_le_abs ((1 / 2 : ℝ) * (swap2 * T.W).trace.re)]
      have hjensen : Real.log 4 - (β / 4) * K0.trace.re ≤ Real.log (Z_beta K0 β) := by
        rw [Z_beta_eq_sum_exp T.hK0 β, ← eigenvalues_sum_eq_trace_re T.hK0]
        have hj := convexOn_exp.map_sum_le
          (t := (Finset.univ : Finset (Fin 2 × Fin 2)))
          (w := fun _ => (1 / 4 : ℝ))
          (p := fun i => -β * T.hK0.eigenvalues i)
          (fun _ _ => by norm_num)
          (by simp [Finset.sum_const, Fintype.card_prod])
          (fun _ _ => Set.mem_univ _)
        simp only [smul_eq_mul, ← Finset.mul_sum] at hj
        have h4 := mul_le_mul_of_nonneg_left hj (by norm_num : (0 : ℝ) ≤ 4)
        have hrew : 4 * Real.exp ((1 / 4 : ℝ) * (-β * ∑ i, T.hK0.eigenvalues i)) =
            Real.exp (Real.log 4 - (β / 4) * ∑ i, T.hK0.eigenvalues i) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
          congr 2; ring
        rw [hrew] at h4
        have hlog := Real.log_le_log (Real.exp_pos _) (by linarith :
          Real.exp (Real.log 4 - (β / 4) * ∑ i, T.hK0.eigenvalues i) ≤
            ∑ i, Real.exp (-β * T.hK0.eigenvalues i))
        rwa [Real.log_exp] at hlog
      rw [Real.log_div (Z_beta_pos T.hK0 β).ne' (Z_beta_pos hHs β).ne', hZ_eq4,
        Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hpos_ch.ne']
      have hβW : 2 * β * η + (β / 4) * K0.trace.re ≤ β * projCrossNormInf T.W := by
        have := mul_le_mul_of_nonneg_left hg_W hβ.le
        linarith
      linarith [hβW, hjensen]
  set x := β * η
  have hx : 0 < x := mul_pos hβ hη
  have hch_eq : Real.cosh x + (1 / 2 : ℝ) * Real.sinh x = (3 + Real.exp (-2 * x)) / 4 * Real.exp x := by
    rw [Real.cosh_eq, Real.sinh_eq]
    have : Real.exp (-2 * x) * Real.exp x = Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have hch_lt : Real.cosh x + (1 / 2 : ℝ) * Real.sinh x < Real.exp x := by
    rw [hch_eq]
    have : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos x]
  have hcx_gt : x < 2 * x - Real.log (Real.cosh x + (1 / 2 : ℝ) * Real.sinh x) := by
    have := Real.log_lt_log (by rw [hch_eq]; positivity) hch_lt
    rw [Real.log_exp] at this; linarith
  have hcx_sub : (2 * x - Real.log (Real.cosh x + (1 / 2 : ℝ) * Real.sinh x)) - x =
      -Real.log ((3 + Real.exp (-2 * x)) / 4) := by
    rw [hch_eq, Real.log_mul (by positivity) (Real.exp_pos x).ne', Real.log_exp]; ring
  have hcx_lt_half : ∀ u : ℝ, 0 < u → -Real.log ((3 + Real.exp (-2 * u)) / 4) < u / 2 := by
    intro u hu
    set y := Real.exp (-u / 2)
    have hy0 : 0 < y := Real.exp_pos _
    have hy1 : y < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hy4 : y ^ 4 = Real.exp (-2 * u) := by
      rw [show y ^ 4 = Real.exp (4 * (-u / 2)) from (Real.exp_nat_mul _ 4).symm]; congr 1; ring
    have hpoly : 4 * y < 3 + y ^ 4 := by
      have : 3 + y ^ 4 - 4 * y = (y - 1) ^ 2 * (y ^ 2 + 2 * y + 3) := by ring
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hy1.ne)]
    have hdiv : y < (3 + Real.exp (-2 * u)) / 4 := by rw [← hy4]; linarith
    have hlog := Real.log_lt_log hy0 hdiv
    rw [Real.log_exp] at hlog; linarith
  have hα0_gt3 : 3 < prop1Alpha0 x := by
    unfold prop1Alpha0; dsimp only
    have hsub_pos : 0 < (2 * x - Real.log (Real.cosh x + (1 / 2 : ℝ) * Real.sinh x)) - x := by linarith
    have hsub_lt : (2 * x - Real.log (Real.cosh x + (1 / 2 : ℝ) * Real.sinh x)) - x < x / 2 := by
      rw [hcx_sub]; exact hcx_lt_half x hx
    rw [lt_div_iff₀ hsub_pos]; linarith
  have hlim := prop1Alpha0_tendsto_three
  refine ⟨by rw [hdl_eq]; ring, by rw [hC_eq, show 2 * β * η = 2 * x by dsimp only [x]; ring]; exact hcx_gt, hC_eq, hα0_gt3, hlim, fun α hα => ?_⟩
  rw [hdl_eq, hC_eq]
  have hα_gt1 : 1 < α := by linarith
  have hden_pos : 0 < (2 * x - Real.log (Real.cosh x + (1 / 2 : ℝ) * Real.sinh x)) - x := by linarith
  have hmul := (div_lt_iff₀ hden_pos).mp hα
  have hrew : (α * β / (2 * (α - 1))) * (2 * η) = α * x / (α - 1) := by
    dsimp only [x]; field_simp [show α - 1 ≠ 0 by linarith]; ring
  rw [hrew, div_lt_iff₀ (sub_pos.mpr hα_gt1), show 2 * β * η = 2 * x by dsimp only [x]; ring]
  linarith

/-- **Proposition 1** (`prop:isit_nondom`, `prop_nondom`):
    Two-qubit non-dominance between `C_β` and `(α · β / (2 · (α - 1))) · Δ_λ` for `α > 3`. -/
theorem prop_nondom {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    (let H_ising := (η : ℂ) • (pauliX ⊗ₖ pauliX)
     sepCost H_ising β < (β / 2) * deltaLambda H_ising ∧
     (β / 2) * deltaLambda H_ising = β * η ∧
     sepCost H_ising β < Real.log 2 ∧
     ∀ α : ℝ, 1 < α → sepCost H_ising β < (α * β / (2 * (α - 1))) * deltaLambda H_ising) ∧
    (let H_swap := (-η : ℝ) • swap2
     (β / 2) * deltaLambda H_swap = β * η ∧
     β * η < sepCost H_swap β ∧
     sepCost H_swap β = 2 * β * η - Real.log (Real.cosh (β * η) + (1 / 2 : ℝ) * Real.sinh (β * η)) ∧
     3 < prop1Alpha0 (β * η) ∧
     Filter.Tendsto prop1Alpha0 (nhdsWithin 0 (Set.Ioi 0)) (nhds 3) ∧
     ∀ α : ℝ, prop1Alpha0 (β * η) < α → (α * β / (2 * (α - 1))) * deltaLambda H_swap < sepCost H_swap β) :=
  ⟨prop_nondom_ising hβ hη, prop_nondom_swap hβ hη⟩

end PauliAndProp1

end PurifiedGibbs
