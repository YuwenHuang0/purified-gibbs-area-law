import PurifiedGibbs.CrossNorms
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# PurifiedGibbs.ProjectiveBounds

Formalizes:
- Decomposition triples `DecompTriple H` (`𝒟(H; L | R)`) and thermal separator cost
  `sepCost H β` (`C_β(H; L | R)`, Eq. (4)).
- Alternating Boltzmann-product Hilbert–Schmidt inequality via Hadamard three-lines
  (`PhragmenLindelof.vertical_strip`).
- **Lemma 3** (`lem_proj_op`, `thm:isit_proj_op`):
  `‖e^{-t·H}‖_{π,2} ≤ ‖e^{-t·H_L}‖_2 · ‖e^{-t·H_R}‖_2 · e^{t · ‖V‖_{π,∞}}`, with equality at `t = 0`.
- **Theorem 1** (`thm_entropic`, `thm:isit_entropic`):
  `S_α(Ψ_β; L L̄) ≤ β · ‖V‖_{π,∞} + log (Z_β(H_0) / Z_β(H))` for all `α ∈ [1/2, ∞]`.
- Bogoliubov inequality via Klein's inequality (`quantumRelEntropy_nonneg`).
- **Corollary 1** (`cor_var`, `cor:isit_var`):
  `S_α(Ψ_β; L L̄) ≤ C_β(H; L | R) ≤ β · (‖W‖_{π,∞} + Re Tr(ρ_0 W)) ≤ β · (‖W‖_{π,∞} + ‖W‖_∞)`.
- **Remark 1** (`rem_pi_vs_op`, `rem:isit_pi_vs_op`):
  Two-qubit swap Hamiltonian counterexample showing `‖·‖_{π,∞}` cannot be replaced by `‖·‖_∞`.
-/

open scoped BigOperators Matrix Kronecker ComplexOrder
open Matrix Complex Filter Topology
set_option linter.unusedSectionVars false

namespace PurifiedGibbs

/-! ### 1. Decomposition Triples and Thermal Separator Cost -/

section SepCost

variable {IL IR : Type*} [Fintype IL] [DecidableEq IL] [Fintype IR] [DecidableEq IR]

/-- Decoupled bipartite operator `K_0 = K_L ⊗ₖ I_R + I_L ⊗ₖ K_R`. -/
def decoupledOp (KL : Matrix IL IL ℂ) (KR : Matrix IR IR ℂ) :
    Matrix (IL × IR) (IL × IR) ℂ :=
  KL ⊗ₖ (1 : Matrix IR IR ℂ) + (1 : Matrix IL IL ℂ) ⊗ₖ KR

lemma conjTranspose_kronecker' {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype n₁] [Fintype n₂] (A : Matrix m₁ m₂ ℂ) (B : Matrix n₁ n₂ ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, StarMul.star_mul, mul_comm]

lemma real_sinh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]

lemma decoupledOp_isHermitian {KL : Matrix IL IL ℂ} {KR : Matrix IR IR ℂ}
    (hKL : KL.IsHermitian) (hKR : KR.IsHermitian) :
    (decoupledOp KL KR).IsHermitian := by
  unfold decoupledOp
  apply Matrix.IsHermitian.add
  · rw [Matrix.IsHermitian, conjTranspose_kronecker', hKL.eq, Matrix.conjTranspose_one]
  · rw [Matrix.IsHermitian, conjTranspose_kronecker', Matrix.conjTranspose_one, hKR.eq]

/-- A Hermitian decomposition triple `(K_L, K_R, W) ∈ 𝒟(H; L | R)` satisfying
    `K_L ⊗ₖ I_R + I_L ⊗ₖ K_R + W = H`. -/
structure DecompTriple (H : Matrix (IL × IR) (IL × IR) ℂ) where
  KL : Matrix IL IL ℂ
  KR : Matrix IR IR ℂ
  W : Matrix (IL × IR) (IL × IR) ℂ
  hKL : KL.IsHermitian
  hKR : KR.IsHermitian
  hW : W.IsHermitian
  eq_sum : decoupledOp KL KR + W = H

lemma DecompTriple.hK0 {H : Matrix (IL × IR) (IL × IR) ℂ} (T : DecompTriple H) :
    (decoupledOp T.KL T.KR).IsHermitian :=
  decoupledOp_isHermitian T.hKL T.hKR

/-- Canonical trivial decomposition `(0, 0, H) ∈ 𝒟(H; L | R)`. -/
def DecompTriple.trivial {H : Matrix (IL × IR) (IL × IR) ℂ} (hH : H.IsHermitian) :
    DecompTriple H where
  KL := 0
  KR := 0
  W := H
  hKL := Matrix.isHermitian_zero
  hKR := Matrix.isHermitian_zero
  hW := hH
  eq_sum := by
    simp [decoupledOp, Matrix.zero_kronecker, Matrix.kronecker_zero]

/-- Objective of the thermal separator cost `C_β(H; L | R)` at triple `T`. -/
noncomputable def sepCostObj {H : Matrix (IL × IR) (IL × IR) ℂ}
    (β : ℝ) (T : DecompTriple H) : ℝ :=
  β * projCrossNormInf T.W + Real.log (Z_beta (decoupledOp T.KL T.KR) β / Z_beta H β)

/-- Eq. (4): Thermal separator cost `C_β(H; L | R)`. -/
noncomputable def sepCost (H : Matrix (IL × IR) (IL × IR) ℂ) (β : ℝ) : ℝ :=
  sInf {c : ℝ | ∃ T : DecompTriple H, c = sepCostObj β T}

lemma sepCost_nonempty {H : Matrix (IL × IR) (IL × IR) ℂ} (hH : H.IsHermitian) (β : ℝ) :
    {c : ℝ | ∃ T : DecompTriple H, c = sepCostObj β T}.Nonempty :=
  ⟨_, DecompTriple.trivial hH, rfl⟩

end SepCost

/-! ### 2. Alternating Boltzmann-Product Inequality via Hadamard Three-Lines -/

section AlternatingProduct

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Alternating product `D 0 * X 0 * D 1 * X 1 * ⋯ * X (q-1) * D q`. -/
noncomputable def altProd : ∀ {q : ℕ}, (Fin (q + 1) → Matrix m m ℂ) → (Fin q → Matrix m m ℂ) → Matrix m m ℂ
  | 0, D, _ => D 0
  | _ + 1, D, X => D 0 * X 0 * altProd (fun i => D i.succ) (fun j => X j.succ)

lemma altProd_update_diagonal_differentiable {q : ℕ} (d : m → ℝ) (t : ℝ)
    (X : Fin q → Matrix m m ℂ) (W : Matrix m m ℂ)
    (z₀ : Fin (q + 1) → ℂ) (i₁ i₂ : Fin (q + 1)) (c : ℂ) :
    Differentiable ℂ (fun w : ℂ =>
      (Wᴴ * altProd
        (fun i => Matrix.diagonal (fun a =>
          Complex.exp (-(Function.update (Function.update z₀ i₁ w) i₂ (c - w) i) * (t * d a : ℂ))))
        X).trace) := by
  have hdiag : ∀ i : Fin (q + 1), ∀ r s : m,
      Differentiable ℂ (fun w : ℂ =>
        Matrix.diagonal (fun a =>
          Complex.exp (-(Function.update (Function.update z₀ i₁ w) i₂ (c - w) i) * (t * d a : ℂ))) r s) := by
    intro i r s
    by_cases hrs : r = s
    · subst hrs
      simp only [Matrix.diagonal_apply_eq]
      apply Differentiable.cexp
      apply Differentiable.mul_const
      apply Differentiable.neg
      by_cases h2 : i = i₂
      · subst h2; simp only [Function.update_self]
        exact (differentiable_const c).sub differentiable_id
      · simp only [Function.update_of_ne h2]
        by_cases h1 : i = i₁
        · subst h1; simp only [Function.update_self]; exact differentiable_id
        · simp only [Function.update_of_ne h1]; exact differentiable_const _
    · simp only [Matrix.diagonal_apply_ne _ hrs]
      exact differentiable_const 0
  have halt : ∀ {p : ℕ} (D : ℂ → Fin (p + 1) → Matrix m m ℂ) (Y : Fin p → Matrix m m ℂ),
      (∀ i r s, Differentiable ℂ (fun w => D w i r s)) →
      ∀ r s, Differentiable ℂ (fun w => altProd (D w) Y r s) := by
    intro p
    induction p with
    | zero => intro D Y hD r s; exact hD 0 r s
    | succ p ih =>
      intro D Y hD r s
      change Differentiable ℂ (fun w => (D w 0 * Y 0 * altProd (fun i => D w i.succ) (fun j => Y j.succ)) r s)
      have h1 : ∀ a b, Differentiable ℂ (fun w => (D w 0 * Y 0) a b) := fun a b => by
        simp only [Matrix.mul_apply]
        exact Differentiable.sum fun k _ => (hD 0 a k).mul_const (Y 0 k b)
      have h2 : ∀ a b, Differentiable ℂ (fun w => altProd (fun i => D w i.succ) (fun j => Y j.succ) a b) :=
        ih (fun w i => D w i.succ) (fun j => Y j.succ) (fun i => hD i.succ)
      simp only [Matrix.mul_apply]
      exact Differentiable.sum fun k _ => (h1 r k).mul (h2 k s)
  have hM := halt
    (fun w i => Matrix.diagonal (fun a =>
      Complex.exp (-(Function.update (Function.update z₀ i₁ w) i₂ (c - w) i) * (t * d a : ℂ))))
    X hdiag
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact Differentiable.sum fun r _ =>
    Differentiable.sum fun k _ => (differentiable_const (Wᴴ r k)).mul (hM k r)

/-- Helper: Hilbert–Schmidt norm of alternating product with at most one real diagonal factor
    (and all others purely imaginary diagonal factors of unit operator norm). -/
lemma hsNorm_altProd_one_active {q : ℕ} (d : m → ℝ) (t : ℝ)
    (X : Fin q → Matrix m m ℂ) (z : Fin (q + 1) → ℂ) (i₀ : Fin (q + 1))
    (h1 : (z i₀).re = 1) (h0 : ∀ i, i ≠ i₀ → (z i).re = 0) :
    hsNorm (altProd (fun i => Matrix.diagonal (fun a => Complex.exp (-z i * (t * d a : ℂ)))) X) ≤
      hsNorm (Matrix.diagonal (fun a => (Real.exp (-t * d a) : ℂ))) * ∏ j : Fin q, opNorm (X j) := by
  have hdiag_op : ∀ i, i ≠ i₀ →
      opNorm (Matrix.diagonal (fun a => Complex.exp (-z i * (t * d a : ℂ)))) ≤ 1 := by
    intro i hi
    refine opNorm_diagonal_le _ zero_le_one fun a => ?_
    rw [Complex.norm_eq_abs, Complex.abs_exp]
    have hre : (-z i * (t * d a : ℂ)).re = 0 := by
      simp [Complex.mul_re, h0 i hi]
    rw [hre, Real.exp_zero]
  have hdiag_hs :
      hsNorm (Matrix.diagonal (fun a => Complex.exp (-z i₀ * (t * d a : ℂ)))) =
        hsNorm (Matrix.diagonal (fun a => (Real.exp (-t * d a) : ℂ))) := by
    have hsq : hsNorm (Matrix.diagonal (fun a => Complex.exp (-z i₀ * (t * d a : ℂ)))) ^ 2 =
        hsNorm (Matrix.diagonal (fun a => (Real.exp (-t * d a) : ℂ))) ^ 2 := by
      rw [hsNorm_sq, hsNorm_sq]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.diagonal_apply_eq, Complex.normSq_eq_norm_sq, Complex.norm_eq_abs,
          Complex.abs_exp, Complex.abs_ofReal, abs_of_pos (Real.exp_pos _)]
        have hre : (-z i₀ * (t * d a : ℂ)).re = -t * d a := by
          simp [Complex.mul_re, h1]
        rw [hre]
      · simp [Matrix.diagonal_apply_ne _ hab]
    have hrt := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (hsNorm_nonneg _), Real.sqrt_sq (hsNorm_nonneg _)] at hrt
  have hgen_op : ∀ {p : ℕ} (D : Fin (p + 1) → Matrix m m ℂ) (Y : Fin p → Matrix m m ℂ),
      (∀ i, opNorm (D i) ≤ 1) → opNorm (altProd D Y) ≤ ∏ j : Fin p, opNorm (Y j) := by
    intro p
    induction p with
    | zero => intro D Y hD; simpa [altProd] using hD 0
    | succ p ih =>
      intro D Y hD
      simp only [altProd, Fin.prod_univ_succ]
      calc opNorm (D 0 * Y 0 * altProd (fun i => D i.succ) (fun j => Y j.succ))
          ≤ opNorm (D 0 * Y 0) * opNorm (altProd (fun i => D i.succ) (fun j => Y j.succ)) :=
              opNorm_mul_le _ _
        _ ≤ (opNorm (D 0) * opNorm (Y 0)) * (∏ j : Fin p, opNorm (Y j.succ)) :=
              mul_le_mul (opNorm_mul_le _ _) (ih _ _ fun i => hD i.succ)
                (opNorm_nonneg _) (mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _))
        _ ≤ (1 * opNorm (Y 0)) * (∏ j : Fin p, opNorm (Y j.succ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hD 0) (opNorm_nonneg _))
                (Finset.prod_nonneg fun _ _ => opNorm_nonneg _)
        _ = opNorm (Y 0) * ∏ j : Fin p, opNorm (Y j.succ) := by rw [one_mul]
  have hgen_hs : ∀ {p : ℕ} (D : Fin (p + 1) → Matrix m m ℂ) (Y : Fin p → Matrix m m ℂ)
      (k : Fin (p + 1)), (∀ i, i ≠ k → opNorm (D i) ≤ 1) →
      hsNorm (altProd D Y) ≤ hsNorm (D k) * ∏ j : Fin p, opNorm (Y j) := by
    intro p
    induction p with
    | zero =>
      intro D Y k _
      have hk : k = 0 := Fin.eq_zero k
      subst hk; simp [altProd]
    | succ p ih =>
      intro D Y k hD
      simp only [altProd, Fin.prod_univ_succ]
      cases k using Fin.cases with
      | zero =>
        have htail := hgen_op (fun i => D i.succ) (fun j => Y j.succ)
          (fun i => hD i.succ (Fin.succ_ne_zero i))
        calc hsNorm (D 0 * Y 0 * altProd (fun i => D i.succ) (fun j => Y j.succ))
            ≤ hsNorm (D 0 * Y 0) * opNorm (altProd (fun i => D i.succ) (fun j => Y j.succ)) :=
                hsNorm_mul_le_hsNorm_opNorm _ _
          _ ≤ (hsNorm (D 0) * opNorm (Y 0)) * (∏ j : Fin p, opNorm (Y j.succ)) :=
                mul_le_mul (hsNorm_mul_le_hsNorm_opNorm _ _) htail
                  (opNorm_nonneg _) (mul_nonneg (hsNorm_nonneg _) (opNorm_nonneg _))
          _ = hsNorm (D 0) * (opNorm (Y 0) * ∏ j : Fin p, opNorm (Y j.succ)) := by ring
      | succ k' =>
        have htail := ih (fun i => D i.succ) (fun j => Y j.succ) k'
          (fun i hi => hD i.succ (fun h => hi (Fin.succ_injective _ h)))
        calc hsNorm (D 0 * Y 0 * altProd (fun i => D i.succ) (fun j => Y j.succ))
            ≤ opNorm (D 0 * Y 0) * hsNorm (altProd (fun i => D i.succ) (fun j => Y j.succ)) :=
                hsNorm_mul_le_opNorm_hsNorm _ _
          _ ≤ (opNorm (D 0) * opNorm (Y 0)) * (hsNorm (D k'.succ) * ∏ j : Fin p, opNorm (Y j.succ)) :=
                mul_le_mul (opNorm_mul_le _ _) htail
                  (hsNorm_nonneg _) (mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _))
          _ ≤ (1 * opNorm (Y 0)) * (hsNorm (D k'.succ) * ∏ j : Fin p, opNorm (Y j.succ)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hD 0 (Fin.succ_ne_zero k').symm) (opNorm_nonneg _))
                  (mul_nonneg (hsNorm_nonneg _) (Finset.prod_nonneg fun _ _ => opNorm_nonneg _))
          _ = hsNorm (D k'.succ) * (opNorm (Y 0) * ∏ j : Fin p, opNorm (Y j.succ)) := by ring
  have hres_hs := hgen_hs _ X i₀ hdiag_op
  rwa [hdiag_hs] at hres_hs

/-- Auxiliary bound on `‖Tr(Wᴴ * altProd)‖` inside the vertical strip for Hadamard three-lines. -/
lemma altProd_diag_norm_bound {q : ℕ} (d : m → ℝ) (t : ℝ)
    (X : Fin q → Matrix m m ℂ) (W : Matrix m m ℂ) (hW : hsNorm W ≤ 1)
    (z : Fin (q + 1) → ℂ) (hz_nonneg : ∀ i, 0 ≤ (z i).re) (hz_sum : ∑ i, (z i).re = 1) :
    ‖(Wᴴ * altProd (fun i => Matrix.diagonal (fun a => Complex.exp (-z i * (t * d a : ℂ)))) X).trace‖ ≤
      hsNorm (Matrix.diagonal (fun a => (Real.exp (-t * d a) : ℂ))) * ∏ j : Fin q, opNorm (X j) := by
  set C := hsNorm (Matrix.diagonal (fun a => (Real.exp (-t * d a) : ℂ))) * ∏ j : Fin q, opNorm (X j)
  have hcs : ∀ M : Matrix m m ℂ, ‖(Wᴴ * M).trace‖ ≤ hsNorm M := by
    intro M
    have htr : (Wᴴ * M).trace = ∑ i : m, ∑ j : m, star (W j i) * M j i := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hle : ‖(Wᴴ * M).trace‖ ≤ ∑ p : m × m, ‖star (W p.2 p.1)‖ * ‖M p.2 p.1‖ := by
      rw [htr, Fintype.sum_prod_type]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
    have hcs' := Real.sum_mul_le_sqrt_mul_sqrt (s := (Finset.univ : Finset (m × m)))
      (fun p => ‖star (W p.2 p.1)‖) (fun p => ‖M p.2 p.1‖)
    have hsumW : ∑ p : m × m, ‖star (W p.2 p.1)‖ ^ 2 = hsNorm W ^ 2 := by
      rw [hsNorm_sq, Fintype.sum_prod_type]
      simp_rw [norm_star, complex_norm_sq_eq_normSq]
      exact Finset.sum_comm
    have hsumM : ∑ p : m × m, ‖M p.2 p.1‖ ^ 2 = hsNorm M ^ 2 := by
      rw [hsNorm_sq, Fintype.sum_prod_type]
      simp_rw [complex_norm_sq_eq_normSq]
      exact Finset.sum_comm
    rw [hsumW, hsumM, Real.sqrt_sq (hsNorm_nonneg W), Real.sqrt_sq (hsNorm_nonneg M)] at hcs'
    exact hle.trans (hcs'.trans (by nlinarith [hsNorm_nonneg M]))
  suffices hmain : ∀ k : ℕ, ∀ z : Fin (q + 1) → ℂ,
      (∀ i, 0 ≤ (z i).re) → (∑ i, (z i).re = 1) →
      (Finset.univ.filter (fun i => (z i).re ≠ 0)).card ≤ k →
      ‖(Wᴴ * altProd (fun i => Matrix.diagonal (fun a => Complex.exp (-z i * (t * d a : ℂ)))) X).trace‖ ≤ C by
    exact hmain (q + 1) z hz_nonneg hz_sum ((Finset.card_le_univ _).trans (by simp))
  intro k
  induction k with
  | zero =>
    intro z _ hsum hcard
    have hempty : Finset.univ.filter (fun i => (z i).re ≠ 0) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hzero : ∑ i, (z i).re = 0 := Finset.sum_eq_zero fun i _ => by
      by_contra h
      have : i ∈ Finset.univ.filter (fun i => (z i).re ≠ 0) := by simp [h]
      simp [hempty] at this
    linarith
  | succ k ih =>
    intro z hnn hsum hcard
    set S := Finset.univ.filter (fun i => (z i).re ≠ 0)
    by_cases hle1 : S.card ≤ 1
    · have hne : S.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have : ∑ i, (z i).re = 0 := Finset.sum_eq_zero fun i _ => by
          by_contra hi
          have : i ∈ S := by simp [S, hi]
          simp [h] at this
        linarith
      obtain ⟨i₀, hi₀⟩ := hne
      have hS_eq : S = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi₀, fun j hj => Finset.card_le_one.mp hle1 j hj i₀ hi₀⟩
      have h0 : ∀ i, i ≠ i₀ → (z i).re = 0 := fun i hi => by
        by_contra hne0
        have : i ∈ S := by simp [S, hne0]
        rw [hS_eq, Finset.mem_singleton] at this
        exact hi this
      have h1 : (z i₀).re = 1 := by
        rw [← hsum]
        exact (Finset.sum_eq_single i₀ (fun i _ hi => h0 i hi) (fun h => absurd (Finset.mem_univ _) h)).symm
      exact (hcs _).trans (hsNorm_altProd_one_active d t X z i₀ h1 h0)
    · have hge2 : 1 < S.card := Nat.lt_of_not_ge hle1
      obtain ⟨i₁, hi₁, i₂, hi₂, hne12⟩ := Finset.one_lt_card.mp hge2
      have hre1_pos : 0 < (z i₁).re :=
        lt_of_le_of_ne (hnn i₁) (Ne.symm (Finset.mem_filter.mp hi₁).2)
      have hre2_pos : 0 < (z i₂).re :=
        lt_of_le_of_ne (hnn i₂) (Ne.symm (Finset.mem_filter.mp hi₂).2)
      set b : ℝ := (z i₁).re + (z i₂).re
      have hb_pos : 0 < b := add_pos hre1_pos hre2_pos
      have hb_le : b ≤ 1 := by
        have := Finset.sum_le_sum_of_subset_of_nonneg
          (s := ({i₁, i₂} : Finset (Fin (q + 1)))) (t := Finset.univ)
          (Finset.subset_univ _) (fun j _ _ => hnn j)
        rw [Finset.sum_pair hne12, hsum] at this
        exact this
      set c : ℂ := (b : ℂ) + Complex.I * (((z i₁).im + (z i₂).im : ℝ) : ℂ)
      let z_of : ℂ → Fin (q + 1) → ℂ := fun w =>
        Function.update (Function.update z i₁ w) i₂ (c - w)
      let g : ℂ → ℂ := fun w =>
        (Wᴴ * altProd (fun i => Matrix.diagonal (fun a => Complex.exp (-(z_of w i) * (t * d a : ℂ)))) X).trace
      have hg_diff : Differentiable ℂ g :=
        altProd_update_diagonal_differentiable d t X W z i₁ i₂ c
      have hdiag_unif : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ b →
          ∀ i : Fin (q + 1), 0 ≤ (z_of w i).re ∧ (z_of w i).re ≤ 1 := by
        intro w hw0 hwb i
        by_cases h2 : i = i₂
        · subst h2
          simp only [z_of, Function.update_self, Complex.sub_re, c, Complex.add_re,
            Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          exact ⟨by linarith, by linarith⟩
        · by_cases h1 : i = i₁
          · subst h1
            simp only [z_of, Function.update_of_ne hne12, Function.update_self]
            exact ⟨hw0, hwb.trans hb_le⟩
          · simp only [z_of, Function.update_of_ne h2, Function.update_of_ne h1]
            exact ⟨hnn i, by
              rw [← hsum]
              exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)⟩
      have hM_unif : ∃ M : ℝ, ∀ w : ℂ, w.re ∈ Set.Ioo 0 b → ‖g w‖ ≤ M := by
        by_cases hm : Nonempty m
        · let Dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun a => |t * d a|)
          let B : ℝ := Real.exp Dmax
          have hB_nn : 0 ≤ B := (Real.exp_pos _).le
          have hdiag_le : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ b → ∀ i,
              opNorm (Matrix.diagonal (fun a => Complex.exp (-(z_of w i) * (t * d a : ℂ)))) ≤ B := by
            intro w hw0 hwb i
            refine opNorm_diagonal_le _ hB_nn fun a => ?_
            rw [Complex.norm_eq_abs, Complex.abs_exp]
            have hre : (-(z_of w i) * (t * d a : ℂ)).re = -(z_of w i).re * (t * d a) := by
              simp [Complex.mul_re]
            rw [hre]
            apply Real.exp_le_exp.mpr
            have hbd := hdiag_unif w hw0 hwb i
            have habs : -(z_of w i).re * (t * d a) ≤ |(z_of w i).re| * |t * d a| := by
              calc -(z_of w i).re * (t * d a) ≤ |-(z_of w i).re * (t * d a)| := le_abs_self _
                _ = |(z_of w i).re| * |t * d a| := by rw [abs_mul, abs_neg]
            calc -(z_of w i).re * (t * d a)
                ≤ |(z_of w i).re| * |t * d a| := habs
              _ ≤ 1 * Dmax := mul_le_mul (by rw [_root_.abs_of_nonneg hbd.1]; exact hbd.2)
                    (Finset.le_sup' (fun a => |t * d a|) (Finset.mem_univ a))
                    (abs_nonneg _) zero_le_one
              _ = Dmax := one_mul _
          have halt_op : ∀ {p : ℕ} (D : Fin (p + 1) → Matrix m m ℂ) (Y : Fin p → Matrix m m ℂ),
              (∀ i, opNorm (D i) ≤ B) →
              opNorm (altProd D Y) ≤ B ^ (p + 1) * ∏ j : Fin p, opNorm (Y j) := by
            intro p
            induction p with
            | zero => intro D Y hD; simpa [altProd] using hD 0
            | succ p ih =>
              intro D Y hD
              simp only [altProd, Fin.prod_univ_succ]
              calc opNorm (D 0 * Y 0 * altProd (fun i => D i.succ) (fun j => Y j.succ))
                  ≤ opNorm (D 0 * Y 0) * opNorm (altProd (fun i => D i.succ) (fun j => Y j.succ)) :=
                      opNorm_mul_le _ _
                _ ≤ (opNorm (D 0) * opNorm (Y 0)) * (B ^ (p + 1) * ∏ j : Fin p, opNorm (Y j.succ)) :=
                      mul_le_mul (opNorm_mul_le _ _) (ih _ _ fun i => hD i.succ)
                        (opNorm_nonneg _) (mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _))
                _ ≤ (B * opNorm (Y 0)) * (B ^ (p + 1) * ∏ j : Fin p, opNorm (Y j.succ)) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right (hD 0) (opNorm_nonneg _))
                        (mul_nonneg (pow_nonneg hB_nn _) (Finset.prod_nonneg fun _ _ => opNorm_nonneg _))
                _ = B ^ (p + 2) * (opNorm (Y 0) * ∏ j : Fin p, opNorm (Y j.succ)) := by ring
          refine ⟨Real.sqrt (Fintype.card m : ℝ) * (B ^ (q + 1) * ∏ j : Fin q, opNorm (X j)), ?_⟩
          intro w hw
          set A := altProd (fun i => Matrix.diagonal (fun a => Complex.exp (-(z_of w i) * (t * d a : ℂ)))) X
          have h1 := hcs A
          have h2 : hsNorm A ≤ Real.sqrt (Fintype.card m : ℝ) * opNorm A := by
            have hsq : hsNorm A ^ 2 ≤ (Fintype.card m : ℝ) * opNorm A ^ 2 := by
              rw [hsNorm_sq, Finset.sum_comm]
              have hcol : ∀ j : m, ∑ i : m, Complex.normSq (A i j) ≤ opNorm A ^ 2 := by
                intro j
                let ej : EuclideanSpace ℂ m := WithLp.equiv 2 (m → ℂ) |>.symm (fun i => if i = j then 1 else 0)
                have hej : ‖ej‖ = 1 := by
                  have hns : ‖ej‖ ^ 2 = 1 := by
                    rw [euclidean_norm_sq, Finset.sum_eq_single j (fun i _ hi => by simp [ej, hi])
                      (fun h => absurd (Finset.mem_univ _) h)]
                    simp [ej]
                  have hrt := congrArg Real.sqrt hns
                  simpa [Real.sqrt_sq (norm_nonneg ej)] using hrt
                have hm := opNorm_mulVec_le A ej
                rw [hej, mul_one] at hm
                have hmv : ‖(Matrix.toEuclideanLin A) ej‖ ^ 2 = ∑ i : m, Complex.normSq (A i j) := by
                  rw [euclidean_norm_sq]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  change Complex.normSq (∑ k : m, A i k * (if k = j then 1 else 0)) = Complex.normSq (A i j)
                  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                nlinarith [norm_nonneg ((Matrix.toEuclideanLin A) ej), opNorm_nonneg A]
              calc ∑ j : m, ∑ i : m, Complex.normSq (A i j)
                  ≤ ∑ _j : m, opNorm A ^ 2 := Finset.sum_le_sum fun j _ => hcol j
                _ = (Fintype.card m : ℝ) * opNorm A ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
            have hrt := Real.sqrt_le_sqrt hsq
            rw [Real.sqrt_sq (hsNorm_nonneg A), Real.sqrt_mul (Nat.cast_nonneg _),
              Real.sqrt_sq (opNorm_nonneg A)] at hrt
            exact hrt
          exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
            (halt_op _ X (hdiag_le w hw.1.le hw.2.le)) (Real.sqrt_nonneg _)))
        · refine ⟨0, fun w _ => ?_⟩
          haveI : IsEmpty m := not_nonempty_iff.mp hm
          simp [g, Matrix.trace]
      have hgrowth : ∃ c' < Real.pi / (b - 0), ∃ B',
          g =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo 0 b)]
            fun w => Real.exp (B' * Real.exp (c' * |w.im|)) := by
        obtain ⟨M, hM⟩ := hM_unif
        refine ⟨0, by rw [sub_zero]; exact div_pos Real.pi_pos hb_pos, 0, ?_⟩
        rw [Asymptotics.isBigO_iff]
        refine ⟨max M 0, ?_⟩
        filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with w hw
        have hre : ‖Real.exp ((0 : ℝ) * Real.exp ((0 : ℝ) * |w.im|))‖ = 1 := by simp
        rw [hre, mul_one]
        exact (hM w hw).trans (le_max_left _ _)
      have hsum_update : ∀ w : ℂ, ∑ i, (z_of w i).re = 1 := by
        intro w
        have : ∑ i, (z_of w i).re - ∑ i, (z i).re = 0 := by
          rw [← Finset.sum_sub_distrib]
          have hsub : ∀ i, i ≠ i₁ → i ≠ i₂ → (z_of w i).re - (z i).re = 0 := fun i hi1 hi2 => by
            simp [z_of, Function.update_of_ne hi2, Function.update_of_ne hi1]
          rw [Finset.sum_eq_add_of_mem (s := Finset.univ) (a := i₁) (b := i₂)
            (Finset.mem_univ _) (Finset.mem_univ _) hne12
            (fun i _ h => hsub i h.1 h.2)]
          simp [z_of, Function.update_of_ne hne12, c, b]
          ring
        linarith
      have hle_0 : ∀ w : ℂ, w.re = 0 → ‖g w‖ ≤ C := by
        intro w hw
        have hnn_w : ∀ i, 0 ≤ (z_of w i).re := fun i => (hdiag_unif w hw.ge (hw.le.trans hb_pos.le) i).1
        have hsub : Finset.univ.filter (fun i => (z_of w i).re ≠ 0) ⊆ S.erase i₁ := by
          intro i hi
          have hne0 := (Finset.mem_filter.mp hi).2
          have hni1 : i ≠ i₁ := by
            intro he; subst he
            simp [z_of, Function.update_of_ne hne12, hw] at hne0
          refine Finset.mem_erase.mpr ⟨hni1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          by_cases h2 : i = i₂
          · subst h2; exact (Finset.mem_filter.mp hi₂).2
          · simpa [z_of, Function.update_of_ne h2, Function.update_of_ne hni1] using hne0
        have hcard_w : (Finset.univ.filter (fun i => (z_of w i).re ≠ 0)).card ≤ k := by
          have := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hi₁)
          omega
        exact ih (z_of w) hnn_w (hsum_update w) hcard_w
      have hle_b : ∀ w : ℂ, w.re = b → ‖g w‖ ≤ C := by
        intro w hw
        have hnn_w : ∀ i, 0 ≤ (z_of w i).re := fun i => (hdiag_unif w (hw.symm ▸ hb_pos.le) hw.le i).1
        have hsub : Finset.univ.filter (fun i => (z_of w i).re ≠ 0) ⊆ S.erase i₂ := by
          intro i hi
          have hne0 := (Finset.mem_filter.mp hi).2
          have hni2 : i ≠ i₂ := by
            intro he; subst he
            simp [z_of, c, hw] at hne0
          refine Finset.mem_erase.mpr ⟨hni2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          by_cases h1 : i = i₁
          · subst h1; exact (Finset.mem_filter.mp hi₁).2
          · simpa [z_of, Function.update_of_ne hni2, Function.update_of_ne h1] using hne0
        have hcard_w : (Finset.univ.filter (fun i => (z_of w i).re ≠ 0)).card ≤ k := by
          have := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hi₂)
          omega
        exact ih (z_of w) hnn_w (hsum_update w) hcard_w
      have hz_eq : z_of (z i₁) = z := by
        funext i
        by_cases h2 : i = i₂
        · subst h2
          simp only [z_of, Function.update_self, c, b]
          apply Complex.ext <;> simp
        · by_cases h1 : i = i₁
          · subst h1; simp [z_of, Function.update_of_ne hne12]
          · simp [z_of, Function.update_of_ne h2, Function.update_of_ne h1]
      have hres := PhragmenLindelof.vertical_strip hg_diff.diffContOnCl hgrowth hle_0 hle_b
        (le_of_lt hre1_pos) (by change (z i₁).re ≤ (z i₁).re + (z i₂).re; linarith [hre2_pos])
      simpa [g, hz_eq] using hres

/-- Alternating Boltzmann-product Hilbert–Schmidt inequality:
    `‖e^{-s_0 H} X_0 e^{-s_1 H} ⋯ X_{q-1} e^{-s_q H}‖_2 ≤ ‖e^{-t H}‖_2 · ∏_j ‖X_j‖_∞`. -/
theorem hsNorm_alternating_boltzmann_le {q : ℕ} {H : Matrix m m ℂ} (hH : H.IsHermitian)
    {t : ℝ} (ht : 0 ≤ t) (s : Fin (q + 1) → ℝ) (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : ∑ i, s i = t)
    (X : Fin q → Matrix m m ℂ) :
    hsNorm (altProd (fun i => boltzmannOp H (s i)) X) ≤
      hsNorm (boltzmannOp H t) * ∏ j : Fin q, opNorm (X j) := by
  by_cases ht0 : t = 0
  · subst ht0
    have hsi : ∀ i, s i = 0 := fun i =>
      le_antisymm (by rw [← hs_sum]; exact Finset.single_le_sum (fun j _ => hs_nn j) (Finset.mem_univ i)) (hs_nn i)
    simp_rw [hsi, boltzmannOp_zero]
    have hgen : ∀ {p : ℕ} (Y : Fin p → Matrix m m ℂ),
        hsNorm (altProd (fun _ => (1 : Matrix m m ℂ)) Y) ≤ hsNorm (1 : Matrix m m ℂ) * ∏ j : Fin p, opNorm (Y j) := by
      intro p; induction p with
      | zero => intro _; simp [altProd]
      | succ p ih =>
        intro Y
        have hstep : altProd (fun _ => (1 : Matrix m m ℂ)) Y =
            Y 0 * altProd (fun _ => (1 : Matrix m m ℂ)) (fun j => Y j.succ) := by
          simp [altProd, Matrix.one_mul]
        rw [hstep, Fin.prod_univ_succ]
        calc hsNorm (Y 0 * altProd (fun _ => (1 : Matrix m m ℂ)) (fun j => Y j.succ))
            ≤ opNorm (Y 0) * hsNorm (altProd (fun _ => (1 : Matrix m m ℂ)) (fun j => Y j.succ)) :=
                hsNorm_mul_le_opNorm_hsNorm _ _
          _ ≤ opNorm (Y 0) * (hsNorm (1 : Matrix m m ℂ) * ∏ j : Fin p, opNorm (Y j.succ)) :=
                mul_le_mul_of_nonneg_left (ih _) (opNorm_nonneg _)
          _ = hsNorm (1 : Matrix m m ℂ) * (opNorm (Y 0) * ∏ j : Fin p, opNorm (Y j.succ)) := by ring
    exact hgen X
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let U := hH.eigenvectorUnitary
  let d := hH.eigenvalues
  let X' : Fin q → Matrix m m ℂ := fun j => (U : Matrix m m ℂ)ᴴ * X j * (U : Matrix m m ℂ)
  let D : Fin (q + 1) → Matrix m m ℂ := fun i => Matrix.diagonal (fun a => (Real.exp (-s i * d a) : ℂ))
  have hconj : ∀ {p : ℕ} (D' : Fin (p + 1) → Matrix m m ℂ) (Y : Fin p → Matrix m m ℂ),
      altProd (fun i => (U : Matrix m m ℂ) * D' i * (U : Matrix m m ℂ)ᴴ) Y =
        (U : Matrix m m ℂ) * altProd D' (fun j => (U : Matrix m m ℂ)ᴴ * Y j * (U : Matrix m m ℂ)) *
          (U : Matrix m m ℂ)ᴴ := by
    intro p; induction p with
    | zero => intro D' Y; simp [altProd]
    | succ p ih =>
      intro D' Y
      change (U : Matrix m m ℂ) * D' 0 * (U : Matrix m m ℂ)ᴴ * Y 0 *
          altProd (fun i => (U : Matrix m m ℂ) * D' i.succ * (U : Matrix m m ℂ)ᴴ) (fun j => Y j.succ) =
        (U : Matrix m m ℂ) * (D' 0 * ((U : Matrix m m ℂ)ᴴ * Y 0 * (U : Matrix m m ℂ)) *
          altProd (fun i => D' i.succ) (fun j => (U : Matrix m m ℂ)ᴴ * Y j.succ * (U : Matrix m m ℂ))) *
          (U : Matrix m m ℂ)ᴴ
      rw [ih (fun i => D' i.succ) (fun j => Y j.succ)]
      simp only [Matrix.mul_assoc]
  have heq_alt : altProd (fun i => boltzmannOp H (s i)) X =
      (U : Matrix m m ℂ) * altProd D X' * (U : Matrix m m ℂ)ᴴ := by
    have hb : (fun i => boltzmannOp H (s i)) = fun i => (U : Matrix m m ℂ) * D i * (U : Matrix m m ℂ)ᴴ := by
      funext i; rw [boltzmannOp_eq_hermFunc hH, hermFunc]
    rw [hb, hconj]
  have hhs_alt : hsNorm (altProd (fun i => boltzmannOp H (s i)) X) = hsNorm (altProd D X') := by
    rw [heq_alt, hsNorm_unitary_right _ ⟨_, unitary_conjTranspose_mem U⟩, hsNorm_unitary_left U]
  have hhs_t : hsNorm (boltzmannOp H t) = hsNorm (Matrix.diagonal (fun a => (Real.exp (-t * d a) : ℂ))) := by
    rw [boltzmannOp_eq_hermFunc hH, hermFunc, hsNorm_unitary_right _ ⟨_, unitary_conjTranspose_mem U⟩,
      hsNorm_unitary_left U]
  have hop_X' : ∀ j : Fin q, opNorm (X' j) = opNorm (X j) := fun j => by
    have h1 := opNorm_unitary_right ((U : Matrix m m ℂ)ᴴ * X j) U
    have h2 := opNorm_unitary_left (⟨_, unitary_conjTranspose_mem U⟩ : Matrix.unitaryGroup m ℂ) (X j)
    exact h1.trans h2
  rw [hhs_alt, hhs_t]
  simp_rw [← hop_X']
  set M := altProd D X'
  by_cases hM : hsNorm M = 0
  · rw [hM]; exact mul_nonneg (hsNorm_nonneg _) (Finset.prod_nonneg fun _ _ => opNorm_nonneg _)
  have hM_pos : 0 < hsNorm M := lt_of_le_of_ne (hsNorm_nonneg M) (Ne.symm hM)
  let W : Matrix m m ℂ := ((hsNorm M : ℂ)⁻¹) • M
  have hW_norm : hsNorm W ≤ 1 := by
    have : hsNorm W = (hsNorm M)⁻¹ * hsNorm M := by
      simp only [W]
      rw [show ((hsNorm M : ℂ)⁻¹) = (((hsNorm M)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        hsNorm_real_smul, abs_of_pos (inv_pos.mpr hM_pos)]
    rw [this, inv_mul_cancel₀ hM_pos.ne']
  have hW_tr : ‖(Wᴴ * M).trace‖ = hsNorm M := by
    have : (Wᴴ * M).trace = (hsNorm M : ℂ) := by
      simp only [W, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have hre : (Mᴴ * M).trace = ((hsNorm M ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · exact (hsNorm_sq_eq_trace_re M).symm
        · exact hermitian_trace_im_zero (by
            have h := Matrix.isHermitian_mul_conjTranspose_self Mᴴ
            simpa [Matrix.conjTranspose_conjTranspose] using h)
      rw [hre]
      simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have hne : (hsNorm M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
      push_cast; field_simp [hne]; ring
    rw [this, Complex.norm_eq_abs, Complex.abs_ofReal, abs_of_pos hM_pos]
  let z : Fin (q + 1) → ℂ := fun i => ((s i / t : ℝ) : ℂ)
  have hz_nn : ∀ i, 0 ≤ (z i).re := fun i => by simp [z, div_nonneg (hs_nn i) ht_pos.le]
  have hz_sum : ∑ i, (z i).re = 1 := by
    simp [z, ← Finset.sum_div, hs_sum, div_self ht_pos.ne']
  have hD_eq : D = fun i => Matrix.diagonal (fun a => Complex.exp (-z i * (t * d a : ℂ))) := by
    funext i; ext a b
    by_cases hab : a = b
    · subst hab
      simp only [D, Matrix.diagonal_apply_eq, z]
      rw [Complex.ofReal_exp]
      congr 1; push_cast; field_simp [ht_pos.ne']; ring
    · simp [D, Matrix.diagonal_apply_ne _ hab]
  rw [← hW_tr]
  change ‖(Wᴴ * altProd D X').trace‖ ≤ _
  rw [hD_eq]
  exact altProd_diag_norm_bound d t X' W hW_norm z hz_nn hz_sum

end AlternatingProduct

/-! ### 3. Euler–Trotter Proof of Lemma 3 (`thm:isit_proj_op`) -/

section ProjectiveExp

variable {IL IR : Type*} [Fintype IL] [DecidableEq IL] [Fintype IR] [DecidableEq IR]

/-- Continuity of `projCrossNorm2`. -/
lemma abs_projCrossNorm2_sub_le (M N : Matrix (IL × IR) (IL × IR) ℂ) :
    |projCrossNorm2 M - projCrossNorm2 N| ≤ (Fintype.card (IL × IL) : ℝ) * hsNorm (M - N) := by
  have h1 : projCrossNorm2 M - projCrossNorm2 N ≤ (Fintype.card (IL × IL) : ℝ) * hsNorm (M - N) := by
    have hadd := projCrossNorm2_add_le N (M - N)
    rw [add_sub_cancel] at hadd
    linarith [projCrossNorm2_le_card_mul_hsNorm (M - N)]
  have h2 : projCrossNorm2 N - projCrossNorm2 M ≤ (Fintype.card (IL × IL) : ℝ) * hsNorm (M - N) := by
    have hadd := projCrossNorm2_add_le M (N - M)
    rw [add_sub_cancel] at hadd
    have hneg : hsNorm (N - M) = hsNorm (M - N) := by
      have : N - M = ((-1 : ℝ) : ℂ) • (M - N) := by ext i j; simp
      rw [this, hsNorm_real_smul]; simp
    have hle := projCrossNorm2_le_card_mul_hsNorm (N - M)
    rw [hneg] at hle
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Absorb `boltzmannOp H δ` onto the last factor of an alternating product. -/
private lemma altProd_boltzmann_absorb {m : Type*} [Fintype m] [DecidableEq m]
    (H : Matrix m m ℂ) {q : ℕ} (s : Fin (q + 1) → ℝ) (X : Fin q → Matrix m m ℂ) (δ : ℝ) :
    altProd (fun i => boltzmannOp H (s i)) X * boltzmannOp H δ =
      altProd (fun i => boltzmannOp H (Function.update s (Fin.last q) (s (Fin.last q) + δ) i)) X := by
  induction q with
  | zero =>
    simp only [altProd]
    rw [← boltzmannOp_add]
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    rw [h0, Function.update_self]
  | succ q ih =>
    simp only [altProd, Matrix.mul_assoc]
    have hne0 : (0 : Fin (q + 2)) ≠ Fin.last (q + 1) := (Fin.last_pos).ne
    rw [Function.update_of_ne hne0]
    congr 2
    have hupd : (fun i : Fin (q + 1) =>
        boltzmannOp H (Function.update s (Fin.last (q + 1)) (s (Fin.last (q + 1)) + δ) i.succ)) =
      (fun i : Fin (q + 1) =>
        boltzmannOp H (Function.update (fun j : Fin (q + 1) => s j.succ)
          (Fin.last q) (s (Fin.last (q + 1)) + δ) i)) := by
      funext i
      by_cases hi : i = Fin.last q
      · subst hi; simp [Fin.succ_last]
      · have hsne : i.succ ≠ Fin.last (q + 1) := by
          intro h; apply hi; exact Fin.succ_injective _ (h.trans (Fin.succ_last q).symm)
        simp [Function.update_of_ne hi, Function.update_of_ne hsne]
    rw [hupd]
    exact ih (fun j => s j.succ) (fun j => X j.succ)

/-- Append `Xnew * boltzmannOp H 0` onto an alternating product. -/
private lemma altProd_boltzmann_append {m : Type*} [Fintype m] [DecidableEq m]
    (H : Matrix m m ℂ) {q : ℕ} (s : Fin (q + 1) → ℝ) (X : Fin q → Matrix m m ℂ)
    (Xnew : Matrix m m ℂ) :
    altProd (fun i => boltzmannOp H (s i)) X * Xnew =
      altProd (fun i : Fin (q + 2) => boltzmannOp H (@Fin.snoc (q + 1) (fun _ => ℝ) s 0 i))
        (@Fin.snoc q (fun _ => Matrix m m ℂ) X Xnew) := by
  induction q with
  | zero =>
    have h0 : @Fin.snoc 1 (fun _ => ℝ) s 0 0 = s 0 := by simp [Fin.snoc]; rfl
    have h1 : @Fin.snoc 1 (fun _ => ℝ) s 0 1 = 0 := by simp [Fin.snoc]
    have hx : @Fin.snoc 0 (fun _ => Matrix m m ℂ) X Xnew 0 = Xnew := by simp [Fin.snoc]
    change boltzmannOp H (s 0) * Xnew =
      boltzmannOp H (@Fin.snoc 1 (fun _ => ℝ) s 0 0) *
        @Fin.snoc 0 (fun _ => Matrix m m ℂ) X Xnew 0 *
        boltzmannOp H (@Fin.snoc 1 (fun _ => ℝ) s 0 1)
    rw [h0, hx, h1, boltzmannOp_zero, Matrix.mul_one]
  | succ q ih =>
    have h0 : @Fin.snoc (q + 2) (fun _ => ℝ) s 0 0 = s 0 := by simp [Fin.snoc]; rfl
    have hx0 : @Fin.snoc (q + 1) (fun _ => Matrix m m ℂ) X Xnew 0 = X 0 := by simp [Fin.snoc]; rfl
    change (boltzmannOp H (s 0) * X 0 *
        altProd (fun i => boltzmannOp H (s i.succ)) (fun j => X j.succ)) * Xnew =
      boltzmannOp H (@Fin.snoc (q + 2) (fun _ => ℝ) s 0 0) *
        @Fin.snoc (q + 1) (fun _ => Matrix m m ℂ) X Xnew 0 *
        altProd (fun i => boltzmannOp H (@Fin.snoc (q + 2) (fun _ => ℝ) s 0 i.succ))
          (fun j => @Fin.snoc (q + 1) (fun _ => Matrix m m ℂ) X Xnew j.succ)
    have hs' : (fun i : Fin (q + 2) => boltzmannOp H (@Fin.snoc (q + 2) (fun _ => ℝ) s 0 i.succ)) =
        (fun i : Fin (q + 2) => boltzmannOp H (@Fin.snoc (q + 1) (fun _ => ℝ) (fun j : Fin (q + 1) => s j.succ) 0 i)) := by
      funext i
      refine congrArg (boltzmannOp H) ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Fin.succ_last]
      · simp only [Fin.snoc]
        have hlt1 : (j.castSucc.succ : Fin (q + 3)).val < q + 2 := by simp
        have hlt2 : (j.castSucc : Fin (q + 2)).val < q + 1 := by simp
        simp only [dif_pos hlt1, dif_pos hlt2]; rfl
    have hx' : (fun j : Fin (q + 1) => @Fin.snoc (q + 1) (fun _ => Matrix m m ℂ) X Xnew j.succ) =
        (@Fin.snoc q (fun _ => Matrix m m ℂ) (fun j : Fin q => X j.succ) Xnew) := by
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [Fin.succ_last]
      · simp only [Fin.snoc]
        have hlt1 : (k.castSucc.succ : Fin (q + 2)).val < q + 1 := by simp
        have hlt2 : (k.castSucc : Fin (q + 1)).val < q := by simp
        simp only [dif_pos hlt1, dif_pos hlt2]; rfl
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, h0, hx0, hs', hx']
    rw [ih (fun j => s j.succ) (fun j => X j.succ)]

/-- Inductive Euler–Trotter bound on a single operator word `e^{-r τ H_0} (E_0 ⋯)` with `N` steps. -/
private lemma altProd_boltzmann_word_bound
    {HL : Matrix IL IL ℂ} {HR : Matrix IR IR ℂ}
    (hHL : HL.IsHermitian) (hHR : HR.IsHermitian)
    {V : Matrix (IL × IR) (IL × IR) ℂ} (D : TensorDecomp V)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ (N : ℕ) (r : ℕ) (qL : ℕ) (sL : Fin (qL + 1) → ℝ) (XL : Fin qL → Matrix IL IL ℂ)
      (qR : ℕ) (sR : Fin (qR + 1) → ℝ) (XR : Fin qR → Matrix IR IR ℂ),
      (∀ i, 0 ≤ sL i) → (∀ i, 0 ≤ sR i) →
      (∑ i, sL i = ∑ i, sR i) →
      let tail := (boltzmannOp (decoupledOp HL HR) τ * (1 - ((τ : ℂ) • V))) ^ N
      let prefL := altProd (fun i => boltzmannOp HL (sL i)) XL
      let prefR := altProd (fun i => boltzmannOp HR (sR i)) XR
      let pref := prefL ⊗ₖ prefR
      projCrossNorm2 (pref * (boltzmannOp (decoupledOp HL HR) ((r : ℝ) * τ) * tail)) ≤
        hsNorm (boltzmannOp HL (∑ i, sL i + ((r + N : ℕ) : ℝ) * τ)) *
        hsNorm (boltzmannOp HR (∑ i, sR i + ((r + N : ℕ) : ℝ) * τ)) *
        (∏ j, opNorm (XL j)) * (∏ j, opNorm (XR j)) *
        (1 + τ * ∑ u : Fin D.q, opNorm (D.A u) * opNorm (D.B u)) ^ N := by
  set Γ := ∑ u : Fin D.q, opNorm (D.A u) * opNorm (D.B u)
  have hΓ_nn : 0 ≤ Γ := D.costInf_nonneg
  intro N
  induction N with
  | zero =>
    intro r qL sL XL qR sR XR hsL_nn hsR_nn hsum_eq
    simp only [pow_zero, Matrix.mul_one, add_zero]
    rw [decoupledOp, boltzmannOp_kronecker_sum, ← Matrix.mul_kronecker_mul]
    rw [altProd_boltzmann_absorb HL sL XL ((r : ℝ) * τ),
        altProd_boltzmann_absorb HR sR XR ((r : ℝ) * τ)]
    set sL' := Function.update sL (Fin.last qL) (sL (Fin.last qL) + (r : ℝ) * τ)
    set sR' := Function.update sR (Fin.last qR) (sR (Fin.last qR) + (r : ℝ) * τ)
    have hsumL : ∑ i, sL' i = ∑ i, sL i + (r : ℝ) * τ := by
      rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,
        Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      ring
    have hsumR : ∑ i, sR' i = ∑ i, sR i + (r : ℝ) * τ := by
      rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,
        Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      ring
    have hsL'_nn : ∀ i, 0 ≤ sL' i := fun i => by
      by_cases hi : i = Fin.last qL
      · subst hi; simp only [sL', Function.update_self]; exact add_nonneg (hsL_nn _) (mul_nonneg (Nat.cast_nonneg r) hτ)
      · simp only [sL', Function.update_of_ne hi]; exact hsL_nn i
    have hsR'_nn : ∀ i, 0 ≤ sR' i := fun i => by
      by_cases hi : i = Fin.last qR
      · subst hi; simp only [sR', Function.update_self]; exact add_nonneg (hsR_nn _) (mul_nonneg (Nat.cast_nonneg r) hτ)
      · simp only [sR', Function.update_of_ne hi]; exact hsR_nn i
    have htot_nn : 0 ≤ ∑ i, sL i + (r : ℝ) * τ :=
      add_nonneg (Finset.sum_nonneg fun i _ => hsL_nn i) (mul_nonneg (Nat.cast_nonneg r) hτ)
    have htotR_nn : 0 ≤ ∑ i, sR i + (r : ℝ) * τ := hsum_eq ▸ htot_nn
    calc projCrossNorm2 (altProd (fun i => boltzmannOp HL (sL' i)) XL ⊗ₖ
            altProd (fun i => boltzmannOp HR (sR' i)) XR)
        ≤ hsNorm (altProd (fun i => boltzmannOp HL (sL' i)) XL) *
            hsNorm (altProd (fun i => boltzmannOp HR (sR' i)) XR) :=
              projCrossNorm2_kronecker_le _ _
      _ ≤ (hsNorm (boltzmannOp HL (∑ i, sL i + (r : ℝ) * τ)) * ∏ j, opNorm (XL j)) *
            (hsNorm (boltzmannOp HR (∑ i, sR i + (r : ℝ) * τ)) * ∏ j, opNorm (XR j)) :=
              mul_le_mul
                (hsNorm_alternating_boltzmann_le hHL htot_nn sL' hsL'_nn hsumL XL)
                (hsNorm_alternating_boltzmann_le hHR htotR_nn sR' hsR'_nn hsumR XR)
                (hsNorm_nonneg _) (mul_nonneg (hsNorm_nonneg _) (Finset.prod_nonneg fun _ _ => opNorm_nonneg _))
      _ = _ := by ring
  | succ N ih =>
    intro r qL sL XL qR sR XR hsL_nn hsR_nn hsum_eq
    set E := boltzmannOp (decoupledOp HL HR) τ
    set tail := (E * (1 - ((τ : ℂ) • V))) ^ N
    have hstep : boltzmannOp (decoupledOp HL HR) ((r : ℝ) * τ) *
        (E * (1 - ((τ : ℂ) • V))) ^ (N + 1) =
        boltzmannOp (decoupledOp HL HR) (((r + 1 : ℕ) : ℝ) * τ) * tail -
          ((τ : ℂ) • (boltzmannOp (decoupledOp HL HR) (((r + 1 : ℕ) : ℝ) * τ) * V * tail)) := by
      rw [pow_succ']
      have he : boltzmannOp (decoupledOp HL HR) ((r : ℝ) * τ) * E =
          boltzmannOp (decoupledOp HL HR) (((r + 1 : ℕ) : ℝ) * τ) := by
        rw [← boltzmannOp_add]
        exact congrArg (boltzmannOp (decoupledOp HL HR)) (by push_cast; ring)
      calc boltzmannOp (decoupledOp HL HR) ((r : ℝ) * τ) * (E * (1 - (τ : ℂ) • V) * tail)
          = (boltzmannOp (decoupledOp HL HR) ((r : ℝ) * τ) * E) * (1 - (τ : ℂ) • V) * tail := by
              simp only [Matrix.mul_assoc]
        _ = boltzmannOp (decoupledOp HL HR) (((r + 1 : ℕ) : ℝ) * τ) * tail -
              ((τ : ℂ) • (boltzmannOp (decoupledOp HL HR) (((r + 1 : ℕ) : ℝ) * τ) * V * tail)) := by
              rw [he, mul_sub, Matrix.mul_one, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    set pL := altProd (fun i => boltzmannOp HL (sL i)) XL
    set pR := altProd (fun i => boltzmannOp HR (sR i)) XR
    have hstep_rw : (pL ⊗ₖ pR) * (boltzmannOp (decoupledOp HL HR) ((r : ℝ) * τ) *
          (E * (1 - ((τ : ℂ) • V))) ^ (N + 1)) =
        (pL ⊗ₖ pR) * (boltzmannOp (decoupledOp HL HR) (((r + 1 : ℕ) : ℝ) * τ) * tail) -
          ((τ : ℂ) • ((pL ⊗ₖ pR) * (boltzmannOp (decoupledOp HL HR) (((r + 1 : ℕ) : ℝ) * τ) * V * tail))) := by
      rw [hstep, mul_sub, Matrix.mul_smul]
    change projCrossNorm2 ((pL ⊗ₖ pR) * (boltzmannOp (decoupledOp HL HR) ((r : ℝ) * τ) *
        (E * (1 - ((τ : ℂ) • V))) ^ (N + 1))) ≤ _
    rw [hstep_rw, sub_eq_add_neg]
    have hneg_smul : -((τ : ℂ) • ((pL ⊗ₖ pR) *
        (boltzmannOp (decoupledOp HL HR) (((r + 1 : ℕ) : ℝ) * τ) * V * tail))) =
        ((-τ : ℝ) : ℂ) • ((pL ⊗ₖ pR) *
          (boltzmannOp (decoupledOp HL HR) (((r + 1 : ℕ) : ℝ) * τ) * V * tail)) := by
      ext i j; simp
    rw [hneg_smul]
    have htri := (projCrossNorm2_add_le
        ((pL ⊗ₖ pR) * (boltzmannOp (decoupledOp HL HR) (((r + 1 : ℕ) : ℝ) * τ) * tail))
        (((-τ : ℝ) : ℂ) • ((pL ⊗ₖ pR) * (boltzmannOp (decoupledOp HL HR) (((r + 1 : ℕ) : ℝ) * τ) * V * tail)))).trans
      (add_le_add_left (projCrossNorm2_real_smul_le (-τ) _) _)
    rw [abs_neg, _root_.abs_of_nonneg hτ] at htri
    -- Bound Term 1 (the `1` branch): `r ↦ r + 1`.
    have hterm1 : projCrossNorm2 ((pL ⊗ₖ pR) *
        (boltzmannOp (decoupledOp HL HR) (((r + 1 : ℕ) : ℝ) * τ) * tail)) ≤
        hsNorm (boltzmannOp HL (∑ i, sL i + ((r + (N + 1) : ℕ) : ℝ) * τ)) *
        hsNorm (boltzmannOp HR (∑ i, sR i + ((r + (N + 1) : ℕ) : ℝ) * τ)) *
        (∏ j, opNorm (XL j)) * (∏ j, opNorm (XR j)) * (1 + τ * Γ) ^ N := by
      have := ih (r + 1) qL sL XL qR sR XR hsL_nn hsR_nn hsum_eq
      have hidx : r + 1 + N = r + (N + 1) := by omega
      simpa [hidx] using this
    -- Bound Term 2 (the `-τ • V` branch): expand `V = ∑ u, A u ⊗ₖ B u`.
    have hterm2 : projCrossNorm2 ((pL ⊗ₖ pR) *
        (boltzmannOp (decoupledOp HL HR) (((r + 1 : ℕ) : ℝ) * τ) * V * tail)) ≤
        hsNorm (boltzmannOp HL (∑ i, sL i + ((r + (N + 1) : ℕ) : ℝ) * τ)) *
        hsNorm (boltzmannOp HR (∑ i, sR i + ((r + (N + 1) : ℕ) : ℝ) * τ)) *
        (∏ j, opNorm (XL j)) * (∏ j, opNorm (XR j)) * Γ * (1 + τ * Γ) ^ N := by
      have hVexp : (pL ⊗ₖ pR) * (boltzmannOp (decoupledOp HL HR) (((r + 1 : ℕ) : ℝ) * τ) * V * tail) =
          ∑ u : Fin D.q,
            ((pL * boltzmannOp HL (((r + 1 : ℕ) : ℝ) * τ) * D.A u) ⊗ₖ
             (pR * boltzmannOp HR (((r + 1 : ℕ) : ℝ) * τ) * D.B u)) *
            (boltzmannOp (decoupledOp HL HR) ((0 : ℕ) * τ) * tail) := by
        conv_lhs => rw [D.eq_sum]
        rw [decoupledOp, boltzmannOp_kronecker_sum]
        simp only [Nat.cast_zero, zero_mul, boltzmannOp_zero, Matrix.one_mul,
          Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [← Matrix.mul_assoc]
        congr 1
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      rw [hVexp]
      refine (projCrossNorm2_sum_le Finset.univ _).trans ?_
      calc ∑ u : Fin D.q, projCrossNorm2
              (((pL * boltzmannOp HL (((r + 1 : ℕ) : ℝ) * τ) * D.A u) ⊗ₖ
                (pR * boltzmannOp HR (((r + 1 : ℕ) : ℝ) * τ) * D.B u)) *
               (boltzmannOp (decoupledOp HL HR) ((0 : ℕ) * τ) * tail))
          ≤ ∑ u : Fin D.q,
              hsNorm (boltzmannOp HL (∑ i, sL i + ((r + (N + 1) : ℕ) : ℝ) * τ)) *
              hsNorm (boltzmannOp HR (∑ i, sR i + ((r + (N + 1) : ℕ) : ℝ) * τ)) *
              (∏ j, opNorm (XL j)) * (∏ j, opNorm (XR j)) *
              (opNorm (D.A u) * opNorm (D.B u)) * (1 + τ * Γ) ^ N := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [altProd_boltzmann_absorb HL sL XL (((r + 1 : ℕ) : ℝ) * τ),
                altProd_boltzmann_absorb HR sR XR (((r + 1 : ℕ) : ℝ) * τ),
                altProd_boltzmann_append HL _ XL (D.A u),
                altProd_boltzmann_append HR _ XR (D.B u)]
            set sL' : Fin (qL + 2) → ℝ := @Fin.snoc (qL + 1) (fun _ => ℝ)
              (Function.update sL (Fin.last qL) (sL (Fin.last qL) + ((r + 1 : ℕ) : ℝ) * τ)) 0
            set sR' : Fin (qR + 2) → ℝ := @Fin.snoc (qR + 1) (fun _ => ℝ)
              (Function.update sR (Fin.last qR) (sR (Fin.last qR) + ((r + 1 : ℕ) : ℝ) * τ)) 0
            set XL' : Fin (qL + 1) → Matrix IL IL ℂ := @Fin.snoc qL (fun _ => Matrix IL IL ℂ) XL (D.A u)
            set XR' : Fin (qR + 1) → Matrix IR IR ℂ := @Fin.snoc qR (fun _ => Matrix IR IR ℂ) XR (D.B u)
            have hsumL' : ∑ i, sL' i = ∑ i, sL i + ((r + 1 : ℕ) : ℝ) * τ := by
              rw [Fin.sum_univ_castSucc]
              simp only [sL', Fin.snoc_castSucc, Fin.snoc_last, add_zero]
              rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,
                Finset.sum_erase_eq_sub (Finset.mem_univ _)]
              ring
            have hsumR' : ∑ i, sR' i = ∑ i, sR i + ((r + 1 : ℕ) : ℝ) * τ := by
              rw [Fin.sum_univ_castSucc]
              simp only [sR', Fin.snoc_castSucc, Fin.snoc_last, add_zero]
              rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,
                Finset.sum_erase_eq_sub (Finset.mem_univ _)]
              ring
            have hsL'_nn : ∀ i, 0 ≤ sL' i := fun i => Fin.lastCases (by simp only [sL', Fin.snoc_last]; exact le_rfl) (fun j => by
              simp only [sL', Fin.snoc_castSucc]
              by_cases hj : j = Fin.last qL
              · subst hj; simp only [Function.update_self]
                exact add_nonneg (hsL_nn _) (mul_nonneg (Nat.cast_nonneg _) hτ)
              · simp only [Function.update_of_ne hj]; exact hsL_nn j) i
            have hsR'_nn : ∀ i, 0 ≤ sR' i := fun i => Fin.lastCases (by simp only [sR', Fin.snoc_last]; exact le_rfl) (fun j => by
              simp only [sR', Fin.snoc_castSucc]
              by_cases hj : j = Fin.last qR
              · subst hj; simp only [Function.update_self]
                exact add_nonneg (hsR_nn _) (mul_nonneg (Nat.cast_nonneg _) hτ)
              · simp only [Function.update_of_ne hj]; exact hsR_nn j) i
            have hstep' := ih 0 (qL + 1) sL' XL' (qR + 1) sR' XR' hsL'_nn hsR'_nn (by rw [hsumL', hsumR', hsum_eq])
            have hpL_snoc : ∏ j : Fin (qL + 1), opNorm (XL' j) =
                (∏ j : Fin qL, opNorm (XL j)) * opNorm (D.A u) := by
              rw [Fin.prod_univ_castSucc]; simp only [XL', Fin.snoc_castSucc, Fin.snoc_last]
            have hpR_snoc : ∏ j : Fin (qR + 1), opNorm (XR' j) =
                (∏ j : Fin qR, opNorm (XR j)) * opNorm (D.B u) := by
              rw [Fin.prod_univ_castSucc]; simp only [XR', Fin.snoc_castSucc, Fin.snoc_last]
            rw [hsumL', hsumR', hpL_snoc, hpR_snoc] at hstep'
            have htotL : ∑ i, sL i + ((r + 1 : ℕ) : ℝ) * τ + ((0 + N : ℕ) : ℝ) * τ =
                ∑ i, sL i + ((r + (N + 1) : ℕ) : ℝ) * τ := by push_cast; ring
            have htotR : ∑ i, sR i + ((r + 1 : ℕ) : ℝ) * τ + ((0 + N : ℕ) : ℝ) * τ =
                ∑ i, sR i + ((r + (N + 1) : ℕ) : ℝ) * τ := by push_cast; ring
            rw [htotL, htotR] at hstep'
            linarith
        _ = _ := by
            simp only [Γ]
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    refine htri.trans ?_
    have := add_le_add hterm1 (mul_le_mul_of_nonneg_left hterm2 hτ)
    linarith [show hsNorm (boltzmannOp HL (∑ i, sL i + ((r + (N + 1) : ℕ) : ℝ) * τ)) *
        hsNorm (boltzmannOp HR (∑ i, sR i + ((r + (N + 1) : ℕ) : ℝ) * τ)) *
        (∏ j, opNorm (XL j)) * (∏ j, opNorm (XR j)) * (1 + τ * Γ) ^ (N + 1) =
      hsNorm (boltzmannOp HL (∑ i, sL i + ((r + (N + 1) : ℕ) : ℝ) * τ)) *
        hsNorm (boltzmannOp HR (∑ i, sR i + ((r + (N + 1) : ℕ) : ℝ) * τ)) *
        (∏ j, opNorm (XL j)) * (∏ j, opNorm (XR j)) * (1 + τ * Γ) ^ N +
      τ * (hsNorm (boltzmannOp HL (∑ i, sL i + ((r + (N + 1) : ℕ) : ℝ) * τ)) *
        hsNorm (boltzmannOp HR (∑ i, sR i + ((r + (N + 1) : ℕ) : ℝ) * τ)) *
        (∏ j, opNorm (XL j)) * (∏ j, opNorm (XR j)) * Γ * (1 + τ * Γ) ^ N) by ring]

/-- Operator-norm bound on `X^N - Y^N`. -/
lemma opNorm_pow_sub_pow_le {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m ℂ) {M : ℝ} (hM : 0 ≤ M) (hX : opNorm X ≤ M) (hY : opNorm Y ≤ M) (N : ℕ) :
    opNorm (X ^ N - Y ^ N) ≤ (N : ℝ) * M ^ (N - 1) * opNorm (X - Y) := by
  induction N with
  | zero => simp [opNorm_nonneg]
  | succ N ih =>
    cases N with
    | zero => simp
    | succ k =>
      have hrew : X ^ (k + 2) - Y ^ (k + 2) =
          X * (X ^ (k + 1) - Y ^ (k + 1)) + (X - Y) * Y ^ (k + 1) := by
        simp only [pow_succ', mul_sub, sub_mul]; abel
      have hpowY : ∀ r : ℕ, opNorm (Y ^ r) ≤ M ^ r := fun r => by
        induction r with
        | zero => simp only [pow_zero]; exact opNorm_one_le
        | succ r ihr =>
          rw [pow_succ', pow_succ']
          exact (opNorm_mul_le _ _).trans (mul_le_mul hY ihr (opNorm_nonneg _) hM)
      rw [hrew]
      calc opNorm (X * (X ^ (k + 1) - Y ^ (k + 1)) + (X - Y) * Y ^ (k + 1))
          ≤ opNorm (X * (X ^ (k + 1) - Y ^ (k + 1))) + opNorm ((X - Y) * Y ^ (k + 1)) :=
              opNorm_add_le _ _
        _ ≤ opNorm X * opNorm (X ^ (k + 1) - Y ^ (k + 1)) + opNorm (X - Y) * opNorm (Y ^ (k + 1)) :=
              add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
        _ ≤ M * (((k + 1 : ℕ) : ℝ) * M ^ k * opNorm (X - Y)) + opNorm (X - Y) * M ^ (k + 1) :=
              add_le_add (mul_le_mul hX ih (opNorm_nonneg _) hM)
                (mul_le_mul_of_nonneg_left (hpowY (k + 1)) (opNorm_nonneg _))
        _ = ((k + 2 : ℕ) : ℝ) * M ^ (k + 1) * opNorm (X - Y) := by push_cast; ring

/-- Operator norm bound on `boltzmannOp H s` for Hermitian `H` and `s ≥ 0`. -/
lemma opNorm_boltzmannOp_le {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) {s : ℝ} (hs : 0 ≤ s) :
    opNorm (boltzmannOp H s) ≤ Real.exp (s * opNorm H) := by
  by_cases hm : Nonempty m
  · rw [boltzmannOp_eq_hermFunc hH, hermFunc, opNorm_unitary_right _ ⟨_, unitary_conjTranspose_mem hH.eigenvectorUnitary⟩,
      opNorm_unitary_left hH.eigenvectorUnitary]
    refine opNorm_diagonal_le _ (Real.exp_pos _).le fun i => ?_
    rw [Complex.norm_eq_abs, Complex.abs_ofReal, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have he := abs_eig_le_opNorm hH i
    nlinarith [neg_abs_le (hH.eigenvalues i)]
  · haveI : IsEmpty m := not_nonempty_iff.mp hm
    refine opNorm_le_of_mulVec _ (Real.exp_pos _).le fun x => ?_
    have : ‖(Matrix.toEuclideanLin (boltzmannOp H s)) x‖ = 0 := by
      have hsq : ‖(Matrix.toEuclideanLin (boltzmannOp H s)) x‖ ^ 2 = 0 := by
        rw [euclidean_norm_sq]; simp
      nlinarith [norm_nonneg ((Matrix.toEuclideanLin (boltzmannOp H s)) x)]
    rw [this]; positivity

/-- Elementary first-order Taylor bound on the matrix exponential:
    `‖e^{-s A} - (1 - s A)‖_∞ ≤ s² ‖A‖_∞² e^{s ‖A‖_∞}` (valid for all `s ≥ 0`, Hermitian `A`). -/
lemma opNorm_boltzmannOp_sub_linear {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) {s : ℝ} (hs : 0 ≤ s) :
    opNorm (boltzmannOp A s - (1 - (s : ℂ) • A)) ≤ (s * opNorm A) ^ 2 * Real.exp (s * opNorm A) := by
  let U := hA.eigenvectorUnitary
  let d := hA.eigenvalues
  have h1 : (1 : Matrix m m ℂ) = (U : Matrix m m ℂ) * 1 * (U : Matrix m m ℂ)ᴴ := by
    rw [Matrix.mul_one, unitary_mul_conjTranspose]
  have hA_eq : A = (U : Matrix m m ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix m m ℂ)ᴴ :=
    hermitian_spectral_eq hA
  have hdiff : boltzmannOp A s - (1 - (s : ℂ) • A) =
      (U : Matrix m m ℂ) * Matrix.diagonal (fun i => ((Real.exp (-s * d i) - (1 - s * d i) : ℝ) : ℂ)) *
        (U : Matrix m m ℂ)ᴴ := by
    rw [boltzmannOp_eq_hermFunc hA, hermFunc]
    conv_lhs => arg 2; arg 1; rw [h1]
    conv_lhs => arg 2; arg 2; arg 2; rw [hA_eq]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal_apply_eq]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hdiff, opNorm_unitary_right _ ⟨_, unitary_conjTranspose_mem U⟩, opNorm_unitary_left U]
  refine opNorm_diagonal_le _ (by positivity) fun i => ?_
  rw [Complex.norm_eq_abs, Complex.abs_ofReal]
  by_cases hm : Nonempty m
  · have hsd : |(-s * d i)| ≤ s * opNorm A := by
      rw [abs_mul, abs_neg, _root_.abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (abs_eig_le_opNorm hA i) hs
    -- Real inequality: `|e^x - 1 - x| ≤ x² * e^|x|` for all `x ∈ ℝ`.
    have hexp_tay : ∀ x : ℝ, |Real.exp x - 1 - x| ≤ x ^ 2 * Real.exp |x| := by
      intro x
      have hge : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      rw [_root_.abs_of_nonneg (by linarith)]
      have hle_pos : ∀ y : ℝ, 0 ≤ y → Real.exp y - 1 - y ≤ y ^ 2 * Real.exp y := by
        intro y hy
        by_cases hy1 : y ≤ 1
        · have hb := Real.exp_bound (show |y| ≤ 1 by rwa [_root_.abs_of_nonneg hy]) (n := 2) (by norm_num)
          have hsub : ∑ m ∈ Finset.range 2, y ^ m / (m.factorial : ℝ) = 1 + y := by
            simp [Finset.sum_range_succ, Nat.factorial]
          rw [hsub, _root_.abs_of_nonneg hy] at hb
          have hval : ((2 : ℕ).succ : ℝ) / ((2 : ℕ).factorial * (2 : ℕ) : ℝ) = 3 / 4 := by
            norm_num [Nat.factorial]
          rw [hval] at hb
          have h1 := (abs_le.mp hb).2
          nlinarith [Real.one_le_exp hy, sq_nonneg y]
        · push_neg at hy1
          nlinarith [Real.exp_pos y, sq_nonneg (y - 1)]
      by_cases hx : 0 ≤ x
      · rw [_root_.abs_of_nonneg hx]; exact hle_pos x hx
      · have hnx : 0 ≤ -x := by linarith
        rw [_root_.abs_of_neg (not_le.mp hx)]
        have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        by_cases hx1 : 1 ≤ -x
        · nlinarith [Real.one_le_exp hnx]
        · have hxabs : |x| ≤ 1 := by rw [_root_.abs_of_neg (not_le.mp hx)]; linarith
          have hb := Real.exp_bound hxabs (n := 2) (by norm_num)
          have hsub : ∑ m ∈ Finset.range 2, x ^ m / (m.factorial : ℝ) = 1 + x := by
            simp [Finset.sum_range_succ, Nat.factorial]
          rw [hsub] at hb
          have : |Real.exp x - (1 + x)| ≤ x ^ 2 * 1 := by
            refine hb.trans ?_
            have hval : ((2 : ℕ).succ : ℝ) / ((2 : ℕ).factorial * (2 : ℕ) : ℝ) = 3 / 4 := by
              norm_num [Nat.factorial]
            rw [hval, _root_.abs_of_neg (not_le.mp hx)]
            nlinarith [sq_nonneg x]
          have : Real.exp x - 1 - x ≤ x ^ 2 := by
            have := (abs_le.mp this).2; linarith
          nlinarith [Real.one_le_exp hnx, sq_nonneg x]
    have hx := hexp_tay (-s * d i)
    have heq_sub : Real.exp (-s * d i) - (1 - s * d i) = Real.exp (-s * d i) - 1 - (-s * d i) := by ring
    rw [heq_sub]
    calc |Real.exp (-s * d i) - 1 - (-s * d i)|
        ≤ (-s * d i) ^ 2 * Real.exp |(-s * d i)| := hx
      _ ≤ (s * opNorm A) ^ 2 * Real.exp (s * opNorm A) := by
            apply mul_le_mul
            · rw [← _root_.sq_abs (-s * d i)]
              exact pow_le_pow_left₀ (abs_nonneg _) hsd 2
            · exact Real.exp_le_exp.mpr hsd
            · exact (Real.exp_pos _).le
            · positivity
  · haveI : IsEmpty m := not_nonempty_iff.mp hm
    exact False.elim (IsEmpty.false i)

/-- **Lemma 3** (`thm:isit_proj_op`, `lem_proj_op`):
    `‖e^{-t·H}‖_{π,2} ≤ ‖e^{-t·H_L}‖_2 · ‖e^{-t·H_R}‖_2 · e^{t · ‖V‖_{π,∞}}`, with equality at `t = 0`. -/
theorem lem_proj_op {HL : Matrix IL IL ℂ} {HR : Matrix IR IR ℂ}
    {V : Matrix (IL × IR) (IL × IR) ℂ}
    (hHL : HL.IsHermitian) (hHR : HR.IsHermitian) (hV : V.IsHermitian)
    {t : ℝ} (ht : 0 ≤ t) :
    projCrossNorm2 (boltzmannOp (decoupledOp HL HR + V) t) ≤
      hsNorm (boltzmannOp HL t) * hsNorm (boltzmannOp HR t) *
        Real.exp (t * projCrossNormInf V) := by
  set H0 := decoupledOp HL HR
  set H := H0 + V
  have hH0 : H0.IsHermitian := decoupledOp_isHermitian hHL hHR
  have hH : H.IsHermitian := hH0.add hV
  by_cases ht0 : t = 0
  · subst ht0
    simp only [boltzmannOp_zero, zero_mul, Real.exp_zero, mul_one]
    have h1 : (1 : Matrix (IL × IR) (IL × IR) ℂ) = (1 : Matrix IL IL ℂ) ⊗ₖ (1 : Matrix IR IR ℂ) :=
      Matrix.one_kronecker_one.symm
    rw [h1]
    exact projCrossNorm2_kronecker_le _ _
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  -- It suffices to prove the bound for every finite tensor decomposition `D` of `V`.
  suffices hD_bound : ∀ D : TensorDecomp V,
      projCrossNorm2 (boltzmannOp H t) ≤
        hsNorm (boltzmannOp HL t) * hsNorm (boltzmannOp HR t) *
          Real.exp (t * ∑ u : Fin D.q, opNorm (D.A u) * opNorm (D.B u)) by
    have hpos_prod : 0 ≤ hsNorm (boltzmannOp HL t) * hsNorm (boltzmannOp HR t) :=
      mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _)
    by_cases hzero : hsNorm (boltzmannOp HL t) * hsNorm (boltzmannOp HR t) = 0
    · obtain ⟨_, D, _⟩ := projCrossNormInf_nonempty V
      exact (hD_bound D).trans_eq (by rw [hzero, zero_mul, zero_mul])
    have hpp : 0 < hsNorm (boltzmannOp HL t) * hsNorm (boltzmannOp HR t) :=
      lt_of_le_of_ne hpos_prod (Ne.symm hzero)
    have hlog_le : (Real.log (projCrossNorm2 (boltzmannOp H t) /
        (hsNorm (boltzmannOp HL t) * hsNorm (boltzmannOp HR t)))) / t ≤ projCrossNormInf V := by
      refine le_projCrossNormInf_of_forall fun D => ?_
      rw [div_le_iff₀ ht_pos]
      by_cases hM : projCrossNorm2 (boltzmannOp H t) = 0
      · have hnn : 0 ≤ t * ∑ u : Fin D.q, opNorm (D.A u) * opNorm (D.B u) :=
          mul_nonneg ht_pos.le D.costInf_nonneg
        rw [hM, zero_div, Real.log_zero]; linarith
      have hMp : 0 < projCrossNorm2 (boltzmannOp H t) :=
        lt_of_le_of_ne (projCrossNorm2_nonneg _) (Ne.symm hM)
      have hdiv : projCrossNorm2 (boltzmannOp H t) /
          (hsNorm (boltzmannOp HL t) * hsNorm (boltzmannOp HR t)) ≤
          Real.exp (t * ∑ u : Fin D.q, opNorm (D.A u) * opNorm (D.B u)) :=
        (div_le_iff₀ hpp).mpr (by linarith [hD_bound D])
      have := Real.log_le_log (div_pos hMp hpp) hdiv
      rw [Real.log_exp] at this; linarith
    by_cases hM : projCrossNorm2 (boltzmannOp H t) = 0
    · rw [hM]; positivity
    have hMp : 0 < projCrossNorm2 (boltzmannOp H t) :=
      lt_of_le_of_ne (projCrossNorm2_nonneg _) (Ne.symm hM)
    have hmul : Real.log (projCrossNorm2 (boltzmannOp H t) /
        (hsNorm (boltzmannOp HL t) * hsNorm (boltzmannOp HR t))) ≤ t * projCrossNormInf V := by
      rw [div_le_iff₀ ht_pos] at hlog_le; linarith
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (div_pos hMp hpp)] at hexp
    exact (div_le_iff₀ hpp).mp hexp |>.trans_eq (mul_comm _ _)
  intro D
  set Γ := ∑ u : Fin D.q, opNorm (D.A u) * opNorm (D.B u)
  have hΓ_nn : 0 ≤ Γ := D.costInf_nonneg
  -- For every `N ≥ 1`, let `τ = t / N`, `X_N = e^{-τ H_0} (I - τ V)`, `Y_N = e^{-τ H}`.
  -- Then `projCrossNorm2 (X_N^N) ≤ ‖e^{-t H_L}‖_2 ‖e^{-t H_R}‖_2 e^{t Γ}`,
  -- and `opNorm (X_N^N - e^{-t H}) ≤ C / N → 0`!
  have hbound_N : ∀ N : ℕ, 1 ≤ N →
      ∃ ε : ℝ, ε = (Fintype.card (IL × IL) : ℝ) * Real.sqrt (Fintype.card (IL × IR) : ℝ) *
          (Real.exp (t * (opNorm H0 + opNorm V)) *
            (t * (opNorm H0 + opNorm V)) ^ 2 * 4 / (N : ℝ)) ∧
        projCrossNorm2 (boltzmannOp H t) ≤
          hsNorm (boltzmannOp HL t) * hsNorm (boltzmannOp HR t) * Real.exp (t * Γ) + ε := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    set τ := t / (N : ℝ)
    have hτ_nn : 0 ≤ τ := div_nonneg ht_pos.le hNpos.le
    set XN := boltzmannOp H0 τ * (1 - (τ : ℂ) • V)
    set YN := boltzmannOp H τ
    have hYN_pow : YN ^ N = boltzmannOp H t := by
      have : ∀ k : ℕ, boltzmannOp H τ ^ k = boltzmannOp H ((k : ℝ) * τ) := fun k => by
        induction k with
        | zero => simp [boltzmannOp_zero]
        | succ k ih =>
          rw [pow_succ, ih, ← boltzmannOp_add]
          exact congrArg (boltzmannOp H) (by push_cast; ring)
      rw [this N, show (N : ℝ) * τ = t by simp [τ]; field_simp [hNpos.ne']]
    -- Bound `projCrossNorm2 (XN ^ N)`.
    have hXN_pi : projCrossNorm2 (XN ^ N) ≤
        hsNorm (boltzmannOp HL t) * hsNorm (boltzmannOp HR t) * Real.exp (t * Γ) := by
      have hw := altProd_boltzmann_word_bound hHL hHR D hτ_nn N 0 0 (fun _ => 0) Fin.elim0
        0 (fun _ => 0) Fin.elim0 (fun _ => le_rfl) (fun _ => le_rfl) rfl
      simp only [altProd, boltzmannOp_zero, Matrix.one_kronecker_one, Matrix.one_mul,
        Nat.cast_zero, zero_mul, Finset.sum_const, Finset.card_fin,
        smul_zero, zero_add, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hw
      have hNt : (N : ℝ) * τ = t := by simp [τ]; field_simp [hNpos.ne']
      rw [hNt] at hw
      refine hw.trans ?_
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _))
      calc (1 + τ * Γ) ^ N ≤ (Real.exp (τ * Γ)) ^ N :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (τ * Γ)]) N
        _ = Real.exp ((N : ℝ) * (τ * Γ)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (t * Γ) := by rw [← mul_assoc, hNt]
    -- Operator-norm bound on `XN`, `YN`, and `XN - YN`.
    set L := opNorm H0 + opNorm V
    have hL_nn : 0 ≤ L := add_nonneg (opNorm_nonneg _) (opNorm_nonneg _)
    set M := Real.exp (τ * L)
    have h1mV_le : opNorm (1 - (τ : ℂ) • V) ≤ 1 + τ * opNorm V := by
      have h1sub : (1 : Matrix (IL × IR) (IL × IR) ℂ) - (τ : ℂ) • V =
          1 + ((-τ : ℝ) : ℂ) • V := by ext i j; simp [sub_eq_add_neg]
      rw [h1sub]
      have ha := opNorm_add_le (1 : Matrix (IL × IR) (IL × IR) ℂ) (((-τ : ℝ) : ℂ) • V)
      rw [opNorm_real_smul, abs_neg, _root_.abs_of_nonneg hτ_nn] at ha
      linarith [opNorm_one_le (m := IL × IR)]
    have hXN_le : opNorm XN ≤ M := by
      calc opNorm XN
          ≤ opNorm (boltzmannOp H0 τ) * opNorm (1 - (τ : ℂ) • V) := opNorm_mul_le _ _
        _ ≤ Real.exp (τ * opNorm H0) * (1 + τ * opNorm V) :=
              mul_le_mul (opNorm_boltzmannOp_le hH0 hτ_nn) h1mV_le (opNorm_nonneg _) (Real.exp_pos _).le
        _ ≤ Real.exp (τ * opNorm H0) * Real.exp (τ * opNorm V) :=
              mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (τ * opNorm V)]) (Real.exp_pos _).le
        _ = M := by rw [← Real.exp_add]; congr 1; simp [L]; ring
    have hYN_le : opNorm YN ≤ M :=
      (opNorm_boltzmannOp_le hH hτ_nn).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (opNorm_add_le H0 V) hτ_nn))
    have hstep_diff : opNorm (XN - YN) ≤ 4 * (τ * L) ^ 2 * Real.exp (τ * L) := by
      have hdecomp : XN - YN =
          (boltzmannOp H0 τ - (1 - (τ : ℂ) • H0)) * (1 - (τ : ℂ) • V) +
            ((τ : ℂ) ^ 2 • (H0 * V)) -
            (boltzmannOp H τ - (1 - (τ : ℂ) • H)) := by
        simp only [XN, YN, H, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, sq]
        abel
      rw [hdecomp]
      have h1 : opNorm ((boltzmannOp H0 τ - (1 - (τ : ℂ) • H0)) * (1 - (τ : ℂ) • V)) ≤
          (τ * L) ^ 2 * Real.exp (τ * L) := by
        have ht1 := opNorm_boltzmannOp_sub_linear hH0 hτ_nn
        have ht2 : opNorm (1 - (τ : ℂ) • V) ≤ Real.exp (τ * opNorm V) :=
          h1mV_le.trans (by linarith [Real.add_one_le_exp (τ * opNorm V)])
        calc opNorm ((boltzmannOp H0 τ - (1 - (τ : ℂ) • H0)) * (1 - (τ : ℂ) • V))
            ≤ ((τ * opNorm H0) ^ 2 * Real.exp (τ * opNorm H0)) * Real.exp (τ * opNorm V) :=
                (opNorm_mul_le _ _).trans (mul_le_mul ht1 ht2 (opNorm_nonneg _) (by positivity))
          _ = (τ * opNorm H0) ^ 2 * Real.exp (τ * L) := by rw [mul_assoc, ← Real.exp_add]; congr 2; simp [L]; ring
          _ ≤ (τ * L) ^ 2 * Real.exp (τ * L) := by
                apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                exact pow_le_pow_left₀ (mul_nonneg hτ_nn (opNorm_nonneg _))
                  (mul_le_mul_of_nonneg_left (by simp only [L]; linarith [opNorm_nonneg V]) hτ_nn) 2
      have h2 : opNorm ((τ : ℂ) ^ 2 • (H0 * V)) ≤ (τ * L) ^ 2 * Real.exp (τ * L) := by
        have hcast : (τ : ℂ) ^ 2 = ((τ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, opNorm_real_smul, _root_.abs_of_nonneg (sq_nonneg τ)]
        calc τ ^ 2 * opNorm (H0 * V)
            ≤ τ ^ 2 * (opNorm H0 * opNorm V) := mul_le_mul_of_nonneg_left (opNorm_mul_le _ _) (sq_nonneg τ)
          _ ≤ (τ * L) ^ 2 := by
                have hprod : opNorm H0 * opNorm V ≤ L ^ 2 := by
                  simp only [L]
                  nlinarith [opNorm_nonneg H0, opNorm_nonneg V]
                exact (mul_le_mul_of_nonneg_left hprod (sq_nonneg τ)).trans_eq (by ring)
          _ ≤ (τ * L) ^ 2 * Real.exp (τ * L) := by
                nlinarith [Real.one_le_exp (mul_nonneg hτ_nn hL_nn), sq_nonneg (τ * L)]
      have h3 : opNorm (boltzmannOp H τ - (1 - (τ : ℂ) • H)) ≤ (τ * L) ^ 2 * Real.exp (τ * L) := by
        refine (opNorm_boltzmannOp_sub_linear hH hτ_nn).trans ?_
        have hHL : opNorm H ≤ L := opNorm_add_le H0 V
        apply mul_le_mul
        · exact pow_le_pow_left₀ (mul_nonneg hτ_nn (opNorm_nonneg _))
            (mul_le_mul_of_nonneg_left hHL hτ_nn) 2
        · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hHL hτ_nn)
        · exact (Real.exp_pos _).le
        · positivity
      have hneg : ∀ A : Matrix (IL × IR) (IL × IR) ℂ, opNorm (-A) = opNorm A := fun A => by
        have : -A = ((-1 : ℝ) : ℂ) • A := by ext i j; simp
        rw [this, opNorm_real_smul]; simp
      have htri_3 : ∀ A B C : Matrix (IL × IR) (IL × IR) ℂ,
          opNorm (A + B - C) ≤ opNorm A + opNorm B + opNorm C := fun A B C => by
        rw [sub_eq_add_neg]
        refine (opNorm_add_le (A + B) (-C)).trans ?_
        rw [hneg C]
        exact add_le_add_right (opNorm_add_le A B) (opNorm C)
      have hT : 0 ≤ (τ * L) ^ 2 * Real.exp (τ * L) := by positivity
      calc opNorm ((boltzmannOp H0 τ - (1 - (τ : ℂ) • H0)) * (1 - (τ : ℂ) • V) +
              (τ : ℂ) ^ 2 • (H0 * V) - (boltzmannOp H τ - (1 - (τ : ℂ) • H)))
          ≤ opNorm ((boltzmannOp H0 τ - (1 - (τ : ℂ) • H0)) * (1 - (τ : ℂ) • V)) +
              opNorm ((τ : ℂ) ^ 2 • (H0 * V)) + opNorm (boltzmannOp H τ - (1 - (τ : ℂ) • H)) :=
              htri_3 _ _ _
        _ ≤ (τ * L) ^ 2 * Real.exp (τ * L) + (τ * L) ^ 2 * Real.exp (τ * L) +
              (τ * L) ^ 2 * Real.exp (τ * L) := add_le_add (add_le_add h1 h2) h3
        _ ≤ 4 * (τ * L) ^ 2 * Real.exp (τ * L) := by linarith
    have hpow_diff : opNorm (XN ^ N - boltzmannOp H t) ≤
        Real.exp (t * L) * (t * L) ^ 2 * 4 / (N : ℝ) := by
      rw [← hYN_pow]
      refine (opNorm_pow_sub_pow_le XN YN (Real.exp_pos _).le hXN_le hYN_le N).trans ?_
      have hM_mul : M ^ (N - 1) * Real.exp (τ * L) = Real.exp (t * L) := by
        rw [← pow_succ, Nat.sub_add_cancel hN, ← Real.exp_nat_mul]
        congr 1; simp [τ]; field_simp [hNpos.ne']
      calc (N : ℝ) * M ^ (N - 1) * opNorm (XN - YN)
          ≤ (N : ℝ) * M ^ (N - 1) * (4 * (τ * L) ^ 2 * Real.exp (τ * L)) :=
              mul_le_mul_of_nonneg_left hstep_diff (mul_nonneg hNpos.le (pow_nonneg (Real.exp_pos _).le _))
        _ = (N : ℝ) * (M ^ (N - 1) * Real.exp (τ * L)) * (4 * (τ * L) ^ 2) := by ring
        _ = Real.exp (t * L) * (t * L) ^ 2 * 4 / (N : ℝ) := by
              rw [hM_mul]; simp [τ]; field_simp [hNpos.ne']; ring
    have hhs_le : hsNorm (XN ^ N - boltzmannOp H t) ≤
        Real.sqrt (Fintype.card (IL × IR) : ℝ) * opNorm (XN ^ N - boltzmannOp H t) := by
      by_cases hne : Nonempty (IL × IR)
      · haveI := hne
        have h := hsNorm_mul_le_opNorm_hsNorm (XN ^ N - boltzmannOp H t) (1 : Matrix (IL × IR) (IL × IR) ℂ)
        rw [Matrix.mul_one, hsNorm_one] at h
        exact h.trans_eq (mul_comm _ _)
      · haveI := not_nonempty_iff.mp hne
        simp [hsNorm]
    have hcont := abs_projCrossNorm2_sub_le (boltzmannOp H t) (XN ^ N)
    have hneg_hs : hsNorm (boltzmannOp H t - XN ^ N) = hsNorm (XN ^ N - boltzmannOp H t) := by
      have : boltzmannOp H t - XN ^ N = ((-1 : ℝ) : ℂ) • (XN ^ N - boltzmannOp H t) := by ext i j; simp
      rw [this, hsNorm_real_smul]; simp
    rw [hneg_hs] at hcont
    refine ⟨_, rfl, ?_⟩
    have hsub := (abs_le.mp hcont).2
    have hce := mul_le_mul_of_nonneg_left
      (hhs_le.trans (mul_le_mul_of_nonneg_left hpow_diff (Real.sqrt_nonneg _)))
      (Nat.cast_nonneg (Fintype.card (IL × IL)))
    linarith
  -- Let `N → ∞`: since `C / N → 0`, the inequality holds with `ε = 0`.
  set K := (Fintype.card (IL × IL) : ℝ) * Real.sqrt (Fintype.card (IL × IR) : ℝ) *
    (Real.exp (t * (opNorm H0 + opNorm V)) * (t * (opNorm H0 + opNorm V)) ^ 2 * 4)
  by_contra hlt
  push_neg at hlt
  set δ := projCrossNorm2 (boltzmannOp H t) -
    hsNorm (boltzmannOp HL t) * hsNorm (boltzmannOp HR t) * Real.exp (t * Γ)
  have hδ : 0 < δ := sub_pos.mpr hlt
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (K / δ) 1)
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := (le_max_right _ _).trans_lt hN_gt
    exact_mod_cast this.le
  obtain ⟨ε, hε_eq, hle⟩ := hbound_N N hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hKδ : K / δ < (N : ℝ) := (le_max_left _ _).trans_lt hN_gt
  have hε_lt : ε < δ := by
    rw [hε_eq, show (Fintype.card (IL × IL) : ℝ) * Real.sqrt (Fintype.card (IL × IR) : ℝ) *
      (Real.exp (t * (opNorm H0 + opNorm V)) * (t * (opNorm H0 + opNorm V)) ^ 2 * 4 / (N : ℝ)) =
      K / (N : ℝ) by simp [K]; ring]
    rw [div_lt_iff₀ hNpos]
    rwa [div_lt_iff₀ hδ, mul_comm] at hKδ
  have hδ_eq : δ = projCrossNorm2 (boltzmannOp H t) -
    hsNorm (boltzmannOp HL t) * hsNorm (boltzmannOp HR t) * Real.exp (t * Γ) := rfl
  linarith

/-! ### 4. Theorem 1, Bogoliubov Inequality, Corollary 1, and Remark 1 -/

/-- **Theorem 1** (`thm:isit_entropic`, `thm_entropic`):
    For `H = H_L ⊗ₖ I_R + I_L ⊗ₖ H_R + V`, `β ≥ 0`, and `α ≥ 1/2`,
    `S_α(Ψ_β; L L̄) ≤ β · ‖V‖_{π,∞} + log (Z_β(H_0) / Z_β(H))`. -/
theorem thm_entropic [Nonempty IL] [Nonempty IR]
    {HL : Matrix IL IL ℂ} {HR : Matrix IR IR ℂ} {V : Matrix (IL × IR) (IL × IR) ℂ}
    (hHL : HL.IsHermitian) (hHR : HR.IsHermitian) (hV : V.IsHermitian)
    {β : ℝ} (hβ : 0 ≤ β) {α : ℝ} (hα : 1 / 2 ≤ α) :
    purifiedRenyi (decoupledOp HL HR + V) β α ≤
      β * projCrossNormInf V +
        Real.log (Z_beta (decoupledOp HL HR) β / Z_beta (decoupledOp HL HR + V) β) := by
  set H0 := decoupledOp HL HR
  set H := H0 + V
  have hH0 : H0.IsHermitian := decoupledOp_isHermitian hHL hHR
  have hH : H.IsHermitian := hH0.add hV
  refine (purifiedRenyi_le_half hH β hα).trans ?_
  rw [lem_schmidt_entropy hH β]
  have hlem3 := lem_proj_op hHL hHR hV (by linarith : 0 ≤ β / 2)
  have hA_eq : A_beta H β = boltzmannOp H (β / 2) := rfl
  have hhs_sq : (hsNorm (boltzmannOp HL (β / 2)) * hsNorm (boltzmannOp HR (β / 2))) ^ 2 =
      Z_beta H0 β := by
    rw [mul_pow, hsNorm_boltzmannOp_half_sq hHL, hsNorm_boltzmannOp_half_sq hHR,
      show 2 * (β / 2) = β by ring]
    exact (Z_beta_kronecker_sum hHL hHR β).symm
  have hhs_eq : hsNorm (boltzmannOp HL (β / 2)) * hsNorm (boltzmannOp HR (β / 2)) =
      Real.sqrt (Z_beta H0 β) := by
    rw [← hhs_sq, Real.sqrt_sq (mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _))]
  rw [hhs_eq] at hlem3
  have hZ0_pos : 0 < Z_beta H0 β := Z_beta_pos hH0 β
  have hZ_pos : 0 < Z_beta H β := Z_beta_pos hH β
  have hA_pos : 0 < projCrossNorm2 (A_beta H β) := by
    by_contra h
    push_neg at h
    have hz : projCrossNorm2 (A_beta H β) = 0 := le_antisymm h (projCrossNorm2_nonneg _)
    have hnorm := projCrossNorm2_eq_sum_opSchmidtVals (A_beta H β)
    rw [hz] at hnorm
    have hall : ∀ i, opSchmidtVals (A_beta H β) i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => opSchmidtVals_nonneg _ j).mp hnorm.symm i (Finset.mem_univ i)
    have hsq := opSchmidtVals_sum_sq (A_beta H β)
    have h0 : hsNorm (A_beta H β) ^ 2 = 0 := by rw [← hsq]; simp [hall]
    linarith [hsNorm_A_beta_sq hH β]
  have hdiv : projCrossNorm2 (A_beta H β) / Real.sqrt (Z_beta H β) ≤
      Real.sqrt (Z_beta H0 β / Z_beta H β) * Real.exp ((β / 2) * projCrossNormInf V) := by
    rw [Real.sqrt_div hZ0_pos.le, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hlem3 (Real.sqrt_nonneg _)
  have hlog := Real.log_le_log (div_pos hA_pos (Real.sqrt_pos.mpr hZ_pos)) hdiv
  rw [Real.log_mul (Real.sqrt_pos.mpr (div_pos hZ0_pos hZ_pos)).ne' (Real.exp_pos _).ne',
    Real.log_sqrt (div_pos hZ0_pos hZ_pos).le, Real.log_exp] at hlog
  linarith

/-- **Theorem 1 at `α = ∞`**. -/
theorem thm_entropic_inf [Nonempty IL] [Nonempty IR]
    {HL : Matrix IL IL ℂ} {HR : Matrix IR IR ℂ} {V : Matrix (IL × IR) (IL × IR) ℂ}
    (hHL : HL.IsHermitian) (hHR : HR.IsHermitian) (hV : V.IsHermitian)
    {β : ℝ} (hβ : 0 ≤ β) :
    purifiedMinEntropy (decoupledOp HL HR + V) β ≤
      β * projCrossNormInf V +
        Real.log (Z_beta (decoupledOp HL HR) β / Z_beta (decoupledOp HL HR + V) β) := by
  have hH : (decoupledOp HL HR + V).IsHermitian := (decoupledOp_isHermitian hHL hHR).add hV
  exact (purifiedMinEntropy_le_renyi hH β (by norm_num : (0 : ℝ) < 1 / 2)).trans
    (thm_entropic hHL hHR hV hβ le_rfl)

/-- Helper: matrix logarithm of `gibbsState H β` equals `-β • H - log(Z_β(H)) • 1`. -/
lemma hermFunc_log_gibbsState {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (β : ℝ) :
    hermFunc (gibbsState_posDef hH β).1 Real.log =
      ((-β : ℝ) : ℂ) • H - ((Real.log (Z_beta H β) : ℝ) : ℂ) • (1 : Matrix m m ℂ) := by
  have hZpos : 0 < Z_beta H β := Z_beta_pos hH β
  let hρ := (gibbsState_posDef hH β).1
  let U := hH.eigenvectorUnitary
  have hρ_eq : gibbsState H β = (U : Matrix m m ℂ) *
      Matrix.diagonal (fun i => ((Real.exp (-β * hH.eigenvalues i) / Z_beta H β : ℝ) : ℂ)) *
      (U : Matrix m m ℂ)ᴴ := by
    unfold gibbsState
    rw [boltzmannOp_eq_hermFunc hH, hermFunc, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal_apply_eq, div_eq_inv_mul]
    · simp [Matrix.diagonal_apply_ne _ hij]
  -- Prove via spectral decomposition of `H` using `hermFunc_log_eq_of_eigenvectors` pattern:
  -- Actually for `ρ = U diag(λ) Uᴴ`, `log ρ = U diag(log λ) Uᴴ` directly!
  let M : Matrix m m ℂ := ((-β : ℝ) : ℂ) • H - ((Real.log (Z_beta H β) : ℝ) : ℂ) • 1
  have hM_eq : M = (U : Matrix m m ℂ) *
      Matrix.diagonal (fun i => ((Real.log (Real.exp (-β * hH.eigenvalues i) / Z_beta H β) : ℝ) : ℂ)) *
      (U : Matrix m m ℂ)ᴴ := by
    have h1 : (1 : Matrix m m ℂ) = (U : Matrix m m ℂ) * 1 * (U : Matrix m m ℂ)ᴴ := by
      rw [Matrix.mul_one, unitary_mul_conjTranspose]
    change ((-β : ℝ) : ℂ) • H - ((Real.log (Z_beta H β) : ℝ) : ℂ) • (1 : Matrix m m ℂ) = _
    conv_lhs => arg 1; arg 2; rw [hermitian_spectral_eq hH]
    conv_lhs => arg 2; arg 2; rw [h1]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_eq, mul_one]
      rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
      push_cast; ring
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  -- Now compare `hermFunc hρ Real.log` and `M` via the unitary overlap `W = U_ρᴴ * U`.
  let W : Matrix m m ℂ := (hρ.eigenvectorUnitary : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ)
  have hdiag_rel : Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * W =
      W * Matrix.diagonal (fun j => ((Real.exp (-β * hH.eigenvalues j) / Z_beta H β : ℝ) : ℂ)) := by
    have h1 : (hρ.eigenvectorUnitary : Matrix m m ℂ) *
        Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
        (hρ.eigenvectorUnitary : Matrix m m ℂ)ᴴ =
        (U : Matrix m m ℂ) *
        Matrix.diagonal (fun j => ((Real.exp (-β * hH.eigenvalues j) / Z_beta H β : ℝ) : ℂ)) *
        (U : Matrix m m ℂ)ᴴ := (hermitian_spectral_eq hρ).symm.trans hρ_eq
    have h2 : (hρ.eigenvectorUnitary : Matrix m m ℂ)ᴴ *
        ((hρ.eigenvectorUnitary : Matrix m m ℂ) * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
          (hρ.eigenvectorUnitary : Matrix m m ℂ)ᴴ) * (U : Matrix m m ℂ) =
        (hρ.eigenvectorUnitary : Matrix m m ℂ)ᴴ *
        ((U : Matrix m m ℂ) * Matrix.diagonal (fun j => ((Real.exp (-β * hH.eigenvalues j) / Z_beta H β : ℝ) : ℂ)) *
          (U : Matrix m m ℂ)ᴴ) * (U : Matrix m m ℂ) := by rw [h1]
    have hL_eq : (hρ.eigenvectorUnitary : Matrix m m ℂ)ᴴ *
        ((hρ.eigenvectorUnitary : Matrix m m ℂ) * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
          (hρ.eigenvectorUnitary : Matrix m m ℂ)ᴴ) * (U : Matrix m m ℂ) =
        Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * W := by
      simp only [W, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (hρ.eigenvectorUnitary : Matrix m m ℂ)ᴴ, unitary_conjTranspose_mul,
        Matrix.one_mul]
    have hR_eq : (hρ.eigenvectorUnitary : Matrix m m ℂ)ᴴ *
        ((U : Matrix m m ℂ) * Matrix.diagonal (fun j => ((Real.exp (-β * hH.eigenvalues j) / Z_beta H β : ℝ) : ℂ)) *
          (U : Matrix m m ℂ)ᴴ) * (U : Matrix m m ℂ) =
        W * Matrix.diagonal (fun j => ((Real.exp (-β * hH.eigenvalues j) / Z_beta H β : ℝ) : ℂ)) := by
      simp only [W, Matrix.mul_assoc, unitary_conjTranspose_mul U, Matrix.mul_one]
    exact hL_eq.symm.trans (h2.trans hR_eq)
  have hlog_rel : Matrix.diagonal (fun i => (Real.log (hρ.eigenvalues i) : ℂ)) * W =
      W * Matrix.diagonal (fun j => ((Real.log (Real.exp (-β * hH.eigenvalues j) / Z_beta H β) : ℝ) : ℂ)) := by
    ext i j
    have hij := congrArg (fun X : Matrix m m ℂ => X i j) hdiag_rel
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hW0 : W i j = 0
    · simp [hW0]
    · have heq_eig : hρ.eigenvalues i = Real.exp (-β * hH.eigenvalues j) / Z_beta H β := by
        have : (hρ.eigenvalues i : ℂ) = ((Real.exp (-β * hH.eigenvalues j) / Z_beta H β : ℝ) : ℂ) :=
          mul_right_cancel₀ hW0 (by linear_combination hij)
        exact_mod_cast this
      rw [heq_eig]; ring
  change hermFunc hρ Real.log = M
  rw [hM_eq]
  unfold hermFunc
  have hmul : (hρ.eigenvectorUnitary : Matrix m m ℂ) *
      Matrix.diagonal (fun i => (Real.log (hρ.eigenvalues i) : ℂ)) *
      (hρ.eigenvectorUnitary : Matrix m m ℂ)ᴴ =
      (hρ.eigenvectorUnitary : Matrix m m ℂ) *
      (Matrix.diagonal (fun i => (Real.log (hρ.eigenvalues i) : ℂ)) * W) *
      (U : Matrix m m ℂ)ᴴ := by
    simp only [W, Matrix.mul_assoc, unitary_mul_conjTranspose U, Matrix.mul_one]
  rw [hmul, hlog_rel]
  simp only [W, ← Matrix.mul_assoc, unitary_mul_conjTranspose hρ.eigenvectorUnitary, Matrix.one_mul]

/-- Exact formula for `D(ρ_0 ‖ ρ_β)` when `H = K_0 + W`. -/
lemma quantumRelEntropy_gibbs_eq {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {K0 H W : Matrix m m ℂ} (hK0 : K0.IsHermitian) (hH : H.IsHermitian)
    (heq : K0 + W = H) (β : ℝ) :
    quantumRelEntropy (gibbsState_posDef hK0 β).1 (gibbsState_posDef hH β).1 =
      β * (gibbsState K0 β * W).trace.re - Real.log (Z_beta K0 β / Z_beta H β) := by
  unfold quantumRelEntropy
  rw [hermFunc_log_gibbsState hK0 β, hermFunc_log_gibbsState hH β]
  have hdiff : (((-β : ℝ) : ℂ) • K0 - ((Real.log (Z_beta K0 β) : ℝ) : ℂ) • 1) -
      (((-β : ℝ) : ℂ) • H - ((Real.log (Z_beta H β) : ℝ) : ℂ) • 1) =
      ((β : ℝ) : ℂ) • W - ((Real.log (Z_beta K0 β / Z_beta H β) : ℝ) : ℂ) • 1 := by
    rw [Real.log_div (Z_beta_pos hK0 β).ne' (Z_beta_pos hH β).ne', ← heq]
    ext i j; simp; ring
  rw [hdiff, mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_smul, gibbsState_trace hK0 β]
  simp [smul_eq_mul, Complex.mul_re]

/-- Bogoliubov inequality: `log (Z_β(K_0) / Z_β(H)) ≤ β · Re Tr(ρ_0 W) ≤ β · ‖W‖_∞`. -/
lemma bogoliubov_ineq {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {K0 H W : Matrix m m ℂ} (hK0 : K0.IsHermitian) (hH : H.IsHermitian) (hW : W.IsHermitian)
    (heq : K0 + W = H) {β : ℝ} (hβ : 0 ≤ β) :
    Real.log (Z_beta K0 β / Z_beta H β) ≤ β * (gibbsState K0 β * W).trace.re ∧
      β * (gibbsState K0 β * W).trace.re ≤ β * opNorm W := by
  have hnn := quantumRelEntropy_nonneg
    (gibbsState_posDef hK0 β) (gibbsState_posDef hH β)
    (gibbsState_trace hK0 β) (gibbsState_trace hH β)
  rw [quantumRelEntropy_gibbs_eq hK0 hH heq β] at hnn
  have htr : (gibbsState K0 β * W).trace.re ≤ opNorm W := by
    have habs := abs_trace_posSemidef_mul_hermitian (gibbsState_posDef hK0 β).posSemidef (gibbsState_trace hK0 β) hW
    exact (le_abs_self _).trans habs
  exact ⟨by linarith, mul_le_mul_of_nonneg_left htr hβ⟩

lemma sepCost_bddBelow [Nonempty IL] [Nonempty IR]
    {H : Matrix (IL × IR) (IL × IR) ℂ} (_hH : H.IsHermitian) {β : ℝ} (hβ : 0 ≤ β) :
    BddBelow {c : ℝ | ∃ T : DecompTriple H, c = sepCostObj β T} := by
  refine ⟨purifiedRenyi H β (1 / 2), ?_⟩
  rintro _ ⟨T, rfl⟩
  have := thm_entropic T.hKL T.hKR T.hW hβ le_rfl
  rwa [T.eq_sum] at this

lemma sepCost_le_obj [Nonempty IL] [Nonempty IR]
    {H : Matrix (IL × IR) (IL × IR) ℂ} (hH : H.IsHermitian) {β : ℝ} (hβ : 0 ≤ β)
    (T : DecompTriple H) :
    sepCost H β ≤ sepCostObj β T :=
  csInf_le (sepCost_bddBelow hH hβ) ⟨T, rfl⟩

/-- **Corollary 1** (`cor:isit_var`, `cor_var`):
    Full chain of boundary-only area-law bounds for all `α ∈ [1/2, ∞]`. -/
theorem cor_var [Nonempty IL] [Nonempty IR]
    {H : Matrix (IL × IR) (IL × IR) ℂ} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 ≤ β) {α : ℝ} (hα : 1 / 2 ≤ α) (T : DecompTriple H) :
    purifiedRenyi H β α ≤ sepCost H β ∧
      sepCost H β ≤ β * (projCrossNormInf T.W + (gibbsState (decoupledOp T.KL T.KR) β * T.W).trace.re) ∧
      β * (projCrossNormInf T.W + (gibbsState (decoupledOp T.KL T.KR) β * T.W).trace.re) ≤
        β * (projCrossNormInf T.W + opNorm T.W) := by
  have h1 : purifiedRenyi H β α ≤ sepCost H β := by
    refine le_csInf (sepCost_nonempty hH β) ?_
    rintro _ ⟨T', rfl⟩
    have := thm_entropic T'.hKL T'.hKR T'.hW hβ hα
    rwa [T'.eq_sum] at this
  have hb := bogoliubov_ineq T.hK0 hH T.hW T.eq_sum hβ
  have h2 : sepCost H β ≤ β * (projCrossNormInf T.W + (gibbsState (decoupledOp T.KL T.KR) β * T.W).trace.re) := by
    refine (sepCost_le_obj hH hβ T).trans ?_
    unfold sepCostObj; linarith [hb.1]
  have h3 : β * (projCrossNormInf T.W + (gibbsState (decoupledOp T.KL T.KR) β * T.W).trace.re) ≤
      β * (projCrossNormInf T.W + opNorm T.W) := by
    linarith [hb.2]
  exact ⟨h1, h2, h3⟩

/-- **Corollary 1 at `α = ∞`**. -/
theorem cor_var_inf [Nonempty IL] [Nonempty IR]
    {H : Matrix (IL × IR) (IL × IR) ℂ} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 ≤ β) (T : DecompTriple H) :
    purifiedMinEntropy H β ≤ sepCost H β ∧
      sepCost H β ≤ β * (projCrossNormInf T.W + opNorm T.W) := by
  have hc := cor_var hH hβ le_rfl T
  exact ⟨(purifiedMinEntropy_le_renyi hH β (by norm_num : (0 : ℝ) < 1 / 2)).trans hc.1, hc.2.1.trans hc.2.2⟩

/-! ### 5. Remark 1: Necessity of the Projective Cross Norm -/

/-- Two-qubit swap operator `S_2` on `ℂ² ⊗ ℂ²` (`S_2 |i, j⟩ = |j, i⟩`). -/
def swap2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun (i, j) (k, l) => if i = l ∧ j = k then 1 else 0

lemma swap2_isHermitian : swap2.IsHermitian := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [swap2, Matrix.conjTranspose_apply, and_comm, eq_comm]

lemma swap2_sq : swap2 * swap2 = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [swap2, Matrix.mul_apply, Matrix.one_apply, Prod.ext_iff, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma swap2_opNorm : opNorm swap2 = 1 := by
  have hle : opNorm swap2 ≤ 1 := by
    refine opNorm_le_of_mulVec _ zero_le_one fun x => ?_
    rw [one_mul]
    have hsq : ‖(Matrix.toEuclideanLin swap2) x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [euclidean_norm_sq, euclidean_norm_sq]
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.toEuclideanLin_apply,
        Matrix.mulVec, dotProduct, swap2]
      ring
    have hrt := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq (norm_nonneg _)] using hrt.le
  have hge : 1 ≤ opNorm swap2 := by
    let e0 : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
      WithLp.equiv 2 _ |>.symm (fun p => if p = (0, 0) then 1 else 0)
    have h1 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [euclidean_norm_sq, Finset.sum_eq_single ((0 : Fin 2), (0 : Fin 2))
          (fun p _ hp => by change Complex.normSq (if p = (0, 0) then 1 else 0) = 0; rw [if_neg hp]; simp)
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [e0]
      have hrt := congrArg Real.sqrt hsq
      simpa [Real.sqrt_sq (norm_nonneg e0)] using hrt
    have h2 : ‖(Matrix.toEuclideanLin swap2) e0‖ = 1 := by
      have hsq : ‖(Matrix.toEuclideanLin swap2) e0‖ ^ 2 = 1 := by
        rw [euclidean_norm_sq]
        simp [Fintype.sum_prod_type, Fin.sum_univ_two, e0, Matrix.toEuclideanLin_apply,
          Matrix.mulVec, dotProduct, swap2]
      have hrt := congrArg Real.sqrt hsq
      simpa [Real.sqrt_sq (norm_nonneg _)] using hrt
    have hm := opNorm_mulVec_le swap2 e0
    rw [h1, h2, mul_one] at hm
    exact hm
  exact le_antisymm hle hge

/-- Exact Boltzmann operator for `H = -η • S_2`: `e^{x S_2} = cosh x · I + sinh x · S_2`. -/
lemma boltzmannOp_neg_swap2 (η t : ℝ) :
    boltzmannOp ((-η : ℝ) • swap2) t =
      (Real.cosh (t * η) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
        (Real.sinh (t * η) : ℂ) • swap2 := by
  have hexp_eq : ∀ x : ℝ, NormedSpace.exp ℂ ((x : ℂ) • swap2) =
      (Real.cosh x : ℂ) • 1 + (Real.sinh x : ℂ) • swap2 := by
    intro x
    let Pplus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 + swap2)
    let Pminus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 - swap2)
    have hsum : Pplus + Pminus = 1 := by ext i j; simp [Pplus, Pminus]; ring
    have hsub : Pplus - Pminus = swap2 := by ext i j; simp [Pplus, Pminus]; ring
    have hp1 : Pplus * Pplus = Pplus := by
      simp only [Pplus, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul,
        Matrix.mul_one, swap2_sq, smul_smul]
      ext i j; simp; ring
    have hm1 : Pminus * Pminus = Pminus := by
      simp only [Pminus, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, Matrix.one_mul,
        Matrix.mul_one, swap2_sq, smul_smul]
      ext i j; simp; ring
    have hpm : Pplus * Pminus = 0 := by
      simp only [Pplus, Pminus, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub, Matrix.one_mul,
        Matrix.mul_one, swap2_sq, smul_smul]
      ext i j; simp; ring
    have hmp : Pminus * Pplus = 0 := by
      simp only [Pplus, Pminus, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_add, Matrix.one_mul,
        Matrix.mul_one, swap2_sq, smul_smul]
      ext i j; simp; ring
    have hpow : ∀ n : ℕ, ((x : ℂ) • (Pplus - Pminus)) ^ n =
        (x : ℂ) ^ n • Pplus + (-x : ℂ) ^ n • Pminus := by
      intro n
      induction n with
      | zero => simp [hsum]
      | succ n ih =>
        have hL : (Pplus - Pminus) * Pplus = Pplus := by rw [sub_mul, hp1, hmp, sub_zero]
        have hR : (Pplus - Pminus) * Pminus = -Pminus := by rw [sub_mul, hpm, hm1, zero_sub]
        have hstep_m : ((x : ℂ) • (Pplus - Pminus)) * ((x : ℂ) ^ n • Pplus + (-x : ℂ) ^ n • Pminus) =
            (x : ℂ) ^ (n + 1) • Pplus + (-x : ℂ) ^ (n + 1) • Pminus := by
          rw [Matrix.smul_mul, mul_add,
            Matrix.mul_smul (Pplus - Pminus) ((x : ℂ) ^ n) Pplus,
            Matrix.mul_smul (Pplus - Pminus) ((-x : ℂ) ^ n) Pminus,
            hL, hR]
          ext i j
          simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul, pow_succ']
          ring
        rw [pow_succ', ih, hstep_m]
    letI : SeminormedRing (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := Matrix.linftyOpSemiNormedRing
    letI : NormedRing (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℂ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
    have hser : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • ((x : ℂ) • (Pplus - Pminus)) ^ n)
        (NormedSpace.exp ℂ ((x : ℂ) • (Pplus - Pminus))) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((x : ℂ) • (Pplus - Pminus))
    have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (x : ℂ)
    have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-x : ℂ)
    have hcomb : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • ((x : ℂ) • (Pplus - Pminus)) ^ n)
        (NormedSpace.exp ℂ (x : ℂ) • Pplus + NormedSpace.exp ℂ (-x : ℂ) • Pminus) := by
      refine ((h1.smul_const Pplus).add (h2.smul_const Pminus)).congr_fun fun n => ?_
      rw [hpow n]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have heq := hser.unique hcomb
    rw [hsub] at heq
    have hx1 : NormedSpace.exp ℂ (x : ℂ) = (Real.exp x : ℂ) := by
      rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
    have hx2 : NormedSpace.exp ℂ (-x : ℂ) = (Real.exp (-x) : ℂ) := by
      rw [← Complex.exp_eq_exp_ℂ, show (-(x : ℂ)) = ((-x : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]
    rw [heq, hx1, hx2]
    simp only [Pplus, Pminus, smul_smul, Real.cosh_eq, Real.sinh_eq]
    ext i j; simp; ring
  have : (-t : ℂ) • ((-η : ℝ) • swap2) = ((t * η : ℝ) : ℂ) • swap2 := by
    ext i j; simp; ring
  unfold boltzmannOp
  rw [this, hexp_eq (t * η)]

lemma Z_beta_neg_swap2 (η β : ℝ) :
    Z_beta ((-η : ℝ) • swap2) β = 4 * Real.cosh (β * η) + 2 * Real.sinh (β * η) := by
  unfold Z_beta
  rw [boltzmannOp_neg_swap2, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
  have htr1 : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).trace = 4 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have htrS : swap2.trace = 2 := by
    simp only [Matrix.trace, Matrix.diag, swap2, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  rw [htr1, htrS]
  simp only [Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  norm_num; ring

/-- Exact `‖A_β(-η S_2)‖_{π,2}` = `2 cosh(β η / 2) + 4 sinh(β η / 2)`. -/
lemma projCrossNorm2_boltzmann_swap2 (η β : ℝ) (hβ : 0 ≤ β) (hη : 0 ≤ η) :
    projCrossNorm2 (A_beta ((-η : ℝ) • swap2) β) =
      2 * Real.cosh (β * η / 2) + 4 * Real.sinh (β * η / 2) := by
  set x := β * η / 2
  have hx : 0 ≤ x := by positivity
  have hsh : 0 ≤ Real.sinh x := real_sinh_nonneg hx
  have hch : 0 ≤ Real.cosh x := (Real.cosh_pos x).le
  have hA : A_beta ((-η : ℝ) • swap2) β =
      (Real.cosh x : ℂ) • 1 + (Real.sinh x : ℂ) • swap2 := by
    unfold A_beta
    rw [boltzmannOp_neg_swap2]
    have hxe : β / 2 * η = x := by simp only [x]; ring
    rw [hxe]
  -- Upper bound via Pauli expansion `S_2 = (1/2) (I⊗I + X⊗X + Y⊗Y + Z⊗Z)`.
  have h_upper : projCrossNorm2 (A_beta ((-η : ℝ) • swap2) β) ≤
      2 * Real.cosh x + 4 * Real.sinh x := by
    let pI : Matrix (Fin 2) (Fin 2) ℂ := 1
    let pX : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if i ≠ j then 1 else 0
    let pY : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
      if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0
    let pZ : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
    have hsI : hsNorm pI * hsNorm pI = 2 := by
      rw [← sq, hsNorm_sq]; simp [pI, Fin.sum_univ_two]; norm_num
    have hsX : hsNorm pX * hsNorm pX = 2 := by
      rw [← sq, hsNorm_sq]; simp [pX, Fin.sum_univ_two]; norm_num
    have hsY : hsNorm pY * hsNorm pY = 2 := by
      rw [← sq, hsNorm_sq]; simp [pY, Fin.sum_univ_two]; norm_num
    have hsZ : hsNorm pZ * hsNorm pZ = 2 := by
      rw [← sq, hsNorm_sq]; simp [pZ, Fin.sum_univ_two]; norm_num
    have hpauli : A_beta ((-η : ℝ) • swap2) β =
        ((Real.cosh x + Real.sinh x / 2 : ℝ) : ℂ) • (pI ⊗ₖ pI) +
        (((Real.sinh x / 2 : ℝ) : ℂ) • (pX ⊗ₖ pX) +
         (((Real.sinh x / 2 : ℝ) : ℂ) • (pY ⊗ₖ pY) +
          ((Real.sinh x / 2 : ℝ) : ℂ) • (pZ ⊗ₖ pZ))) := by
      rw [hA]
      ext ⟨i, j⟩ ⟨k, l⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp only [pI, pX, pY, pZ, swap2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, ne_eq,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_self,
          and_false, false_and, ↓reduceIte, not_true_eq_false, not_false_eq_true,
          mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] <;>
        (try push_cast) <;> (try ring) <;> (try (rw [Complex.I_sq]; ring))
    rw [hpauli]
    have h1 := projCrossNorm2_real_smul_le (Real.cosh x + Real.sinh x / 2) (pI ⊗ₖ pI)
    have h2 := projCrossNorm2_real_smul_le (Real.sinh x / 2) (pX ⊗ₖ pX)
    have h3 := projCrossNorm2_real_smul_le (Real.sinh x / 2) (pY ⊗ₖ pY)
    have h4 := projCrossNorm2_real_smul_le (Real.sinh x / 2) (pZ ⊗ₖ pZ)
    rw [_root_.abs_of_nonneg (by linarith)] at h1
    rw [_root_.abs_of_nonneg (by linarith)] at h2 h3 h4
    have k1 : projCrossNorm2 (pI ⊗ₖ pI) ≤ 2 := (projCrossNorm2_kronecker_le pI pI).trans_eq hsI
    have k2 : projCrossNorm2 (pX ⊗ₖ pX) ≤ 2 := (projCrossNorm2_kronecker_le pX pX).trans_eq hsX
    have k3 : projCrossNorm2 (pY ⊗ₖ pY) ≤ 2 := (projCrossNorm2_kronecker_le pY pY).trans_eq hsY
    have k4 : projCrossNorm2 (pZ ⊗ₖ pZ) ≤ 2 := (projCrossNorm2_kronecker_le pZ pZ).trans_eq hsZ
    have ha1 := projCrossNorm2_add_le
      (((Real.cosh x + Real.sinh x / 2 : ℝ) : ℂ) • (pI ⊗ₖ pI))
      (((Real.sinh x / 2 : ℝ) : ℂ) • (pX ⊗ₖ pX) +
       (((Real.sinh x / 2 : ℝ) : ℂ) • (pY ⊗ₖ pY) + ((Real.sinh x / 2 : ℝ) : ℂ) • (pZ ⊗ₖ pZ)))
    have ha2 := projCrossNorm2_add_le
      (((Real.sinh x / 2 : ℝ) : ℂ) • (pX ⊗ₖ pX))
      (((Real.sinh x / 2 : ℝ) : ℂ) • (pY ⊗ₖ pY) + ((Real.sinh x / 2 : ℝ) : ℂ) • (pZ ⊗ₖ pZ))
    have ha3 := projCrossNorm2_add_le
      (((Real.sinh x / 2 : ℝ) : ℂ) • (pY ⊗ₖ pY))
      (((Real.sinh x / 2 : ℝ) : ℂ) • (pZ ⊗ₖ pZ))
    nlinarith
  -- Lower bound via duality with the unitary test operator `P = swap2` (`‖swap2‖_∞ = 1`).
  have h_lower : 2 * Real.cosh x + 4 * Real.sinh x ≤
      projCrossNorm2 (A_beta ((-η : ℝ) • swap2) β) := by
    have htr_val : (swap2ᴴ * bipartiteRearrange (A_beta ((-η : ℝ) • swap2) β)).trace.re =
        2 * Real.cosh x + 4 * Real.sinh x := by
      rw [swap2_isHermitian.eq, hA]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, bipartiteRearrange,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, swap2,
        Fintype.sum_prod_type, Fin.sum_univ_two, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      norm_num; simp only [Real.cosh_eq, Real.sinh_eq]; ring
    refine le_projCrossNorm2_of_forall fun D => ?_
    rw [← htr_val]
    have hC_sum : bipartiteRearrange (A_beta ((-η : ℝ) • swap2) β) =
        ∑ u : Fin D.q, bipartiteRearrange (D.A u ⊗ₖ D.B u) := by
      conv_lhs => arg 1; rw [D.eq_sum]
      ext ⟨iL, jL⟩ ⟨iR, jR⟩
      simp [bipartiteRearrange, Matrix.sum_apply]
    rw [hC_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    let a_vec : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
      (WithLp.equiv 2 (Fin 2 × Fin 2 → ℂ)).symm (fun p => D.A u p.1 p.2)
    let b_vec : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
      (WithLp.equiv 2 (Fin 2 × Fin 2 → ℂ)).symm (fun q => star (D.B u q.1 q.2))
    have ha : ‖a_vec‖ = hsNorm (D.A u) := by
      have hsq : ‖a_vec‖ ^ 2 = hsNorm (D.A u) ^ 2 := by
        rw [euclidean_norm_sq, hsNorm_sq, Fintype.sum_prod_type]; rfl
      have hrt := congrArg Real.sqrt hsq
      simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (hsNorm_nonneg _)] using hrt
    have hb : ‖b_vec‖ = hsNorm (D.B u) := by
      have hsq : ‖b_vec‖ ^ 2 = hsNorm (D.B u) ^ 2 := by
        rw [euclidean_norm_sq, hsNorm_sq, Fintype.sum_prod_type]
        simp [b_vec, Complex.normSq_conj]
      have hrt := congrArg Real.sqrt hsq
      simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (hsNorm_nonneg _)] using hrt
    calc (swap2ᴴ * bipartiteRearrange (D.A u ⊗ₖ D.B u)).trace.re
        = (∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
            star (swap2 p q) * (D.A u p.1 p.2 * D.B u q.1 q.2)).re := by
            congr 1
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
              bipartiteRearrange_kronecker]
            exact Finset.sum_comm
      _ = (@inner ℂ _ _ (Matrix.toEuclideanLin swap2 b_vec) a_vec).re := by
            congr 1
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp only [dotProduct]
            refine Finset.sum_congr rfl fun p _ => ?_
            have hp : star ((WithLp.equiv 2 (Fin 2 × Fin 2 → ℂ)) (Matrix.toEuclideanLin swap2 b_vec)) p =
                ∑ q : Fin 2 × Fin 2, star (swap2 p q) * D.B u q.1 q.2 := by
              change star (∑ q : Fin 2 × Fin 2, swap2 p q * star (D.B u q.1 q.2)) = _
              simp [star_sum, StarMul.star_mul, mul_comm]
            rw [hp, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => by
              have ha_eq : (WithLp.equiv 2 (Fin 2 × Fin 2 → ℂ)) a_vec p = D.A u p.1 p.2 := rfl
              rw [ha_eq]; ring
      _ ≤ ‖@inner ℂ _ _ (Matrix.toEuclideanLin swap2 b_vec) a_vec‖ := complex_re_le_norm _
      _ ≤ ‖Matrix.toEuclideanLin swap2 b_vec‖ * ‖a_vec‖ := norm_inner_le_norm _ _
      _ ≤ (opNorm swap2 * ‖b_vec‖) * ‖a_vec‖ :=
            mul_le_mul_of_nonneg_right (opNorm_mulVec_le swap2 b_vec) (norm_nonneg a_vec)
      _ = hsNorm (D.A u) * hsNorm (D.B u) := by rw [swap2_opNorm, one_mul, ha, hb, mul_comm]
  exact le_antisymm h_upper h_lower

/-- **Remark 1** (`rem:isit_pi_vs_op`, `rem_pi_vs_op`):
    At `β · η = 3` on the two-qubit swap Hamiltonian `H = -η · S_2`, replacing `‖W‖_{π,∞}`
    by `‖W‖_∞` violates Theorem 1 (`β · ‖H‖_∞ + log(4 / Z_β(H)) < S_{1/2}(Ψ_β; L L̄)`). -/
theorem rem_pi_vs_op {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (hprod : β * η = 3) :
    let H := (-η : ℝ) • swap2
    β * opNorm H + Real.log (Z_beta (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) β / Z_beta H β) <
      purifiedRenyi H β (1 / 2) := by
  intro H
  have hH : H.IsHermitian := by
    change ((-η : ℝ) • swap2).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, swap2_isHermitian.eq]; simp
  rw [lem_schmidt_entropy hH β, projCrossNorm2_boltzmann_swap2 η β hβ.le hη.le,
    Z_beta_neg_swap2 η β, hprod]
  have hZ0 : Z_beta (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) β = 4 := by
    unfold Z_beta boltzmannOp; simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hopH : opNorm H = η := by
    change opNorm (((-η : ℝ) : ℂ) • swap2) = η
    rw [opNorm_real_smul, abs_neg, abs_of_pos hη, swap2_opNorm, mul_one]
  rw [hZ0, hopH, hprod]
  -- Simplify RHS: `2 * log ((2 cosh(3/2) + 4 sinh(3/2)) / √Z) = log ((2 cosh(3/2) + 4 sinh(3/2))² / Z)`.
  set Z := 4 * Real.cosh 3 + 2 * Real.sinh 3
  set S := 2 * Real.cosh (3 / 2) + 4 * Real.sinh (3 / 2)
  have hZpos : 0 < Z := by
    have : Z = 3 * Real.exp 3 + Real.exp (-3) := by
      simp only [Z, Real.cosh_eq, Real.sinh_eq]; ring
    rw [this]; positivity
  have hSpos : 0 < S := by
    have : S = 3 * Real.exp (3 / 2) - Real.exp (-3 / 2) := by
      simp only [S, Real.cosh_eq, Real.sinh_eq]; ring
    rw [this]
    have : Real.exp (-3 / 2) < Real.exp (3 / 2) := Real.exp_lt_exp.mpr (by norm_num)
    linarith [Real.exp_pos (3 / 2)]
  -- Compare exponentials: `e^3 * (4 / Z) < S^2 / Z`, i.e., `4 * e^3 < S^2`!
  -- Check: `S = 3 e^{3/2} - e^{-3/2}`, so `S^2 = 9 e^3 - 6 + e^{-3} > 4 e^3` since `5 e^3 > 6`!
  have hkey : 4 * Real.exp 3 < S ^ 2 := by
    have hS_eq : S = 3 * Real.exp (3 / 2) - Real.exp (-3 / 2) := by
      simp only [S, Real.cosh_eq, Real.sinh_eq]; ring
    rw [hS_eq]
    have he1 : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by
      rw [sq, ← Real.exp_add]; norm_num
    have he2 : Real.exp (3 / 2) * Real.exp (-3 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    have he3 : Real.exp (-3 / 2) ^ 2 = Real.exp (-3) := by
      rw [sq, ← Real.exp_add]; norm_num
    have h1 : 1 < Real.exp 3 := Real.one_lt_exp_iff.mpr (by norm_num)
    nlinarith [Real.exp_pos (-3)]
  have hlog_lhs : 3 + Real.log (4 / Z) = Real.log (4 * Real.exp 3 / Z) := by
    conv_lhs => arg 1; rw [← Real.log_exp 3]
    rw [← Real.log_mul (Real.exp_pos 3).ne' (div_pos (by norm_num) hZpos).ne']
    congr 1; ring
  have hlog_rhs : 2 * Real.log (S / Real.sqrt Z) = Real.log (S ^ 2 / Z) := by
    have : 2 * Real.log (S / Real.sqrt Z) = Real.log ((S / Real.sqrt Z) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [this, div_pow, Real.sq_sqrt hZpos.le]
  rw [hlog_lhs, hlog_rhs]
  exact Real.log_lt_log (by positivity) (div_lt_div_of_pos_right hkey hZpos)

end ProjectiveExp

end PurifiedGibbs
