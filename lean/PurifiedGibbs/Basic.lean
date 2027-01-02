import Mathlib.Analysis.Matrix
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen

/-!
# PurifiedGibbs.Basic

Foundational definitions and theorems for the Lean 4 formalization of:
*Rényi Entanglement Area Laws for Purified Gibbs States: Sharp Threshold and Upper Bounds*.

Contents:
1. Hilbert-Schmidt (`hsNorm`) and spectral l₂→l₂ operator (`opNorm`) norms, submultiplicativity,
   unitary invariance, Hermitian spectral formula, and Kronecker product bounds.
2. Matrix exponential (`boltzmannOp`), spectral formula, partition function (`Z_beta`),
   Boltzmann half-operator (`A_beta`), and Gibbs state (`gibbsState`).
3. Bipartite rearrangement (`bipartiteRearrange`), reduced purified Gibbs state
   (`purifiedMarginalLL`), and local product unitary basis invariance (Appendix A(c)).
4. Classical and purified quantum Rényi entropies (`renyiEntropy`, `minEntropy`,
   `purifiedRenyi`, `purifiedMinEntropy`), Rényi monotonicity on `(0, ∞]`,
   high-order comparison `S_α ≤ (α/(α-1)) S_∞`, rank upper bound `S_α ≤ log R`,
   and Klein's inequality `D(τ ‖ ω) ≥ 0`.
-/

open scoped BigOperators Matrix Kronecker ComplexOrder
open Matrix

namespace PurifiedGibbs

/-! ### Helper lemmas for unitary matrices and Hermitian traces -/

lemma unitary_conjTranspose_mem {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) : (U : Matrix m m ℂ)ᴴ ∈ Matrix.unitaryGroup m ℂ := by
  have h1 : (U : Matrix m m ℂ) * (U : Matrix m m ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have h2 : (U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  exact Matrix.mem_unitaryGroup_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using h2)

lemma unitary_mul_conjTranspose {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) : (U : Matrix m m ℂ) * (U : Matrix m m ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

lemma unitary_conjTranspose_mul {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) : (U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2

lemma hermitian_spectral_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix m m ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
  simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hA.spectral_theorem

lemma hermitian_trace_eq_sum_eigenvalues {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    A.trace = ∑ i : m, (hA.eigenvalues i : ℂ) := by
  have hspec := hermitian_spectral_eq hA
  conv_lhs => rw [hspec]
  rw [Matrix.trace_mul_cycle, unitary_conjTranspose_mul, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag]

lemma eigenvalues_sum_eq_trace_re {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) :
    ∑ i : m, hρ.eigenvalues i = ρ.trace.re := by
  have h := hermitian_trace_eq_sum_eigenvalues hρ
  rw [h]
  simp [Complex.re_sum]

lemma hermitian_trace_im_zero {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) : A.trace.im = 0 := by
  rw [hermitian_trace_eq_sum_eigenvalues hA]
  simp [Complex.im_sum]

lemma complex_mul_star_self_re (z : ℂ) : (z * star z).re = Complex.normSq z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

lemma complex_star_mul_self_re (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [mul_comm, complex_mul_star_self_re]

lemma complex_norm_sq_eq_normSq (z : ℂ) : ‖z‖ ^ 2 = Complex.normSq z := by
  rw [Complex.normSq_eq_norm_sq]

lemma complex_re_le_norm (z : ℂ) : z.re ≤ ‖z‖ :=
  RCLike.re_le_norm z

lemma posSemidef_conjTranspose_mul_mul {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) (B : Matrix m n ℂ) :
    (Bᴴ * A * B).PosSemidef := by
  refine ⟨Matrix.isHermitian_conjTranspose_mul_mul B hA.1, fun x => ?_⟩
  have h := hA.2 (B.mulVec x)
  have heq : star x ⬝ᵥ (Bᴴ * A * B).mulVec x = star (B.mulVec x) ⬝ᵥ A.mulVec (B.mulVec x) := by
    simp only [Matrix.star_mulVec, dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rwa [heq]

lemma posDef_mul_mul_conjTranspose_of_unitary {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosDef) (U : Matrix.unitaryGroup m ℂ) :
    ((U : Matrix m m ℂ) * A * (U : Matrix m m ℂ)ᴴ).PosDef := by
  refine ⟨Matrix.isHermitian_mul_mul_conjTranspose (U : Matrix m m ℂ) hA.1, fun x hx => ?_⟩
  let y := (U : Matrix m m ℂ)ᴴ.mulVec x
  have hy : y ≠ 0 := by
    intro h0
    apply hx
    have h1 := congrArg (U : Matrix m m ℂ).mulVec h0
    simp only [y, Matrix.mulVec_mulVec, unitary_mul_conjTranspose, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact h1
  have h := hA.2 y hy
  have heq : star x ⬝ᵥ ((U : Matrix m m ℂ) * A * (U : Matrix m m ℂ)ᴴ).mulVec x =
      star y ⬝ᵥ A.mulVec y := by
    simp only [y, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rwa [heq]

lemma posSemidef_smul_real_nonneg {m : Type*} [Fintype m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) • A).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.1.eq]; simp
  · have hmul : ((r : ℂ) • A).mulVec x = (r : ℂ) • A.mulVec x := by
      ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hmul, dotProduct_smul, smul_eq_mul]
    have hx := Complex.le_def.mp (hA.2 x)
    rw [Complex.le_def]
    constructor
    · simp [Complex.mul_re]; exact mul_nonneg hr hx.1
    · simp [Complex.mul_im, ← hx.2]

/-! ### 1. Hilbert-Schmidt and Spectral Operator Norms -/

section Norms

variable {m n k p q : Type*} [Fintype m] [Fintype n] [Fintype k] [Fintype p] [Fintype q]

/-- Hilbert-Schmidt (Frobenius) norm of a complex matrix:
    `‖A‖₂ = √(∑ i, ∑ j, |A i j|²)`. -/
noncomputable def hsNorm (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, Complex.normSq (A i j))

lemma hsNorm_nonneg (A : Matrix m n ℂ) : 0 ≤ hsNorm A :=
  Real.sqrt_nonneg _

lemma hsNorm_sq (A : Matrix m n ℂ) :
    hsNorm A ^ 2 = ∑ i : m, ∑ j : n, Complex.normSq (A i j) := by
  unfold hsNorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

lemma hsNorm_sq_eq_trace_re (A : Matrix m n ℂ) :
    hsNorm A ^ 2 = (Aᴴ * A).trace.re := by
  rw [hsNorm_sq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact (complex_star_mul_self_re (A i j)).symm

lemma hsNorm_sq_eq_trace_mul_conj_re (A : Matrix m n ℂ) :
    hsNorm A ^ 2 = (A * Aᴴ).trace.re := by
  rw [hsNorm_sq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (complex_mul_star_self_re (A i j)).symm

@[simp] lemma hsNorm_zero : hsNorm (0 : Matrix m n ℂ) = 0 := by
  simp [hsNorm]

@[simp] lemma hsNorm_conjTranspose (A : Matrix m n ℂ) : hsNorm Aᴴ = hsNorm A := by
  have h : hsNorm Aᴴ ^ 2 = hsNorm A ^ 2 := by
    rw [hsNorm_sq_eq_trace_re, conjTranspose_conjTranspose, hsNorm_sq_eq_trace_mul_conj_re]
  nlinarith [hsNorm_nonneg Aᴴ, hsNorm_nonneg A]

lemma hsNorm_smul (c : ℂ) (A : Matrix m n ℂ) : hsNorm (c • A) = ‖c‖ * hsNorm A := by
  have h : hsNorm (c • A) ^ 2 = (‖c‖ * hsNorm A) ^ 2 := by
    rw [mul_pow, hsNorm_sq, hsNorm_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.smul_apply, Complex.normSq_mul, Complex.normSq_eq_norm_sq, mul_pow]
  nlinarith [hsNorm_nonneg (c • A), mul_nonneg (norm_nonneg c) (hsNorm_nonneg A)]

lemma hsNorm_real_smul (r : ℝ) (A : Matrix m n ℂ) : hsNorm ((r : ℂ) • A) = |r| * hsNorm A := by
  rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs]

lemma hsNorm_add_le (A B : Matrix m n ℂ) : hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  have hsq : hsNorm (A + B) ^ 2 ≤ (hsNorm A + hsNorm B) ^ 2 := by
    rw [add_sq, hsNorm_sq, hsNorm_sq, hsNorm_sq]
    have hsplit : ∑ i : m, ∑ j : n, Complex.normSq ((A + B) i j) =
        (∑ i, ∑ j, Complex.normSq (A i j)) +
        (∑ i, ∑ j, Complex.normSq (B i j)) +
        2 * ∑ i, ∑ j, (A i j * star (B i j)).re := by
      simp only [Matrix.add_apply, Complex.normSq_add, Complex.star_def,
        Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsplit]
    have hcs : ∑ i : m, ∑ j : n, (A i j * star (B i j)).re ≤ hsNorm A * hsNorm B := by
      have h1 : ∑ i : m, ∑ j : n, (A i j * star (B i j)).re ≤
          ∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        calc (A i j * star (B i j)).re
            ≤ ‖A i j * star (B i j)‖ := complex_re_le_norm _
          _ = ‖A i j‖ * ‖B i j‖ := by rw [norm_mul, norm_star]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
        (fun x => ‖A x.1 x.2‖) (fun x => ‖B x.1 x.2‖)
      have h2' : (∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖) ^ 2 ≤
          (∑ i : m, ∑ j : n, Complex.normSq (A i j)) *
          (∑ i : m, ∑ j : n, Complex.normSq (B i j)) := by
        simp only [Fintype.sum_prod_type] at h2
        simpa only [Complex.normSq_eq_norm_sq] using h2
      have hrhs : hsNorm A * hsNorm B =
          Real.sqrt ((∑ i : m, ∑ j : n, Complex.normSq (A i j)) *
                     (∑ i : m, ∑ j : n, Complex.normSq (B i j))) := by
        unfold hsNorm
        rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)]
      calc ∑ i : m, ∑ j : n, (A i j * star (B i j)).re
          ≤ ∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖ := h1
        _ ≤ Real.sqrt ((∑ i, ∑ j, Complex.normSq (A i j)) * (∑ i, ∑ j, Complex.normSq (B i j))) :=
            Real.le_sqrt_of_sq_le h2'
        _ = hsNorm A * hsNorm B := hrhs.symm
    linarith
  nlinarith [hsNorm_nonneg (A + B), hsNorm_nonneg A, hsNorm_nonneg B]

lemma hsNorm_eq_zero_iff (A : Matrix m n ℂ) : hsNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : m, ∑ j : n, Complex.normSq (A i j) = 0 := by
      rw [← hsNorm_sq, h, zero_pow two_ne_zero]
    ext i j
    have hi : ∑ j' : n, Complex.normSq (A i j') = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)).mp hsq i (Finset.mem_univ i)
    have hij : Complex.normSq (A i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hi j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hij
  · rintro rfl; exact hsNorm_zero

lemma hsNorm_kronecker (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    hsNorm (A ⊗ₖ B) = hsNorm A * hsNorm B := by
  have hsq : hsNorm (A ⊗ₖ B) ^ 2 = (hsNorm A * hsNorm B) ^ 2 := by
    rw [mul_pow, hsNorm_sq, hsNorm_sq, hsNorm_sq]
    simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Complex.normSq_mul]
    calc ∑ i : m, ∑ a : p, ∑ j : n, ∑ b : q, Complex.normSq (A i j) * Complex.normSq (B a b)
        = ∑ i : m, ∑ j : n, ∑ a : p, ∑ b : q, Complex.normSq (A i j) * Complex.normSq (B a b) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : m, ∑ j : n, Complex.normSq (A i j) * (∑ a : p, ∑ b : q, Complex.normSq (B a b)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp_rw [← Finset.mul_sum]
      _ = (∑ i : m, ∑ j : n, Complex.normSq (A i j)) * (∑ a : p, ∑ b : q, Complex.normSq (B a b)) := by
            simp_rw [← Finset.sum_mul]
  nlinarith [hsNorm_nonneg (A ⊗ₖ B), mul_nonneg (hsNorm_nonneg A) (hsNorm_nonneg B)]

lemma hsNorm_diagonal (d : m → ℝ) [DecidableEq m] :
    hsNorm (Matrix.diagonal (fun i => (d i : ℂ))) = Real.sqrt (∑ i : m, d i ^ 2) := by
  unfold hsNorm
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diagonal_apply_eq, Complex.normSq_ofReal, sq]
  · intro j _ hj; simp [Matrix.diagonal_apply_ne _ hj.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma hsNorm_one [DecidableEq m] :
    hsNorm (1 : Matrix m m ℂ) = Real.sqrt (Fintype.card m : ℝ) := by
  have h := hsNorm_diagonal (fun _ : m => (1 : ℝ))
  have h1 : Matrix.diagonal (fun _ : m => ((1 : ℝ) : ℂ)) = (1 : Matrix m m ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [h1] at h
  simpa using h

lemma hsNorm_reindex {m' n' : Type*} [Fintype m'] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℂ) :
    hsNorm (Matrix.reindex e₁ e₂ A) = hsNorm A := by
  unfold hsNorm
  congr 1
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← e₁.sum_comp (fun i => ∑ j : n', Complex.normSq (A (e₁.symm i) (e₂.symm j)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.symm_apply_apply]
  rw [← e₂.sum_comp (fun j => Complex.normSq (A i (e₂.symm j)))]
  simp only [Equiv.symm_apply_apply]

/-- Spectral (l₂ → l₂) operator norm of a complex matrix:
    `‖A‖_∞ = ‖Matrix.toEuclideanLin A‖_{L(l₂(n), l₂(m))}`. -/
noncomputable def opNorm [DecidableEq n] (A : Matrix m n ℂ) : ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

lemma opNorm_nonneg [DecidableEq n] (A : Matrix m n ℂ) : 0 ≤ opNorm A :=
  ContinuousLinearMap.opNorm_nonneg _

lemma opNorm_mulVec_le [DecidableEq n] (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin A x‖ ≤ opNorm A * ‖x‖ :=
  ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin A).toContinuousLinearMap x

lemma opNorm_le_of_mulVec [DecidableEq n] (A : Matrix m n ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℂ n, ‖Matrix.toEuclideanLin A x‖ ≤ C * ‖x‖) :
    opNorm A ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC h

@[simp] lemma opNorm_zero [DecidableEq n] : opNorm (0 : Matrix m n ℂ) = 0 := by
  apply le_antisymm
  · exact opNorm_le_of_mulVec 0 le_rfl (fun x => by simp)
  · exact opNorm_nonneg _

lemma opNorm_smul [DecidableEq n] (c : ℂ) (A : Matrix m n ℂ) :
    opNorm (c • A) = ‖c‖ * opNorm A := by
  unfold opNorm
  have h : (Matrix.toEuclideanLin (c • A)).toContinuousLinearMap =
      c • (Matrix.toEuclideanLin A).toContinuousLinearMap := by
    ext x i
    simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [h]
  exact norm_smul c ((Matrix.toEuclideanLin A).toContinuousLinearMap)

lemma opNorm_real_smul [DecidableEq n] (r : ℝ) (A : Matrix m n ℂ) :
    opNorm ((r : ℂ) • A) = |r| * opNorm A := by
  rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs]

lemma opNorm_add_le [DecidableEq n] (A B : Matrix m n ℂ) :
    opNorm (A + B) ≤ opNorm A + opNorm B := by
  refine opNorm_le_of_mulVec (A + B) (add_nonneg (opNorm_nonneg A) (opNorm_nonneg B)) fun x => ?_
  calc ‖Matrix.toEuclideanLin (A + B) x‖
      = ‖Matrix.toEuclideanLin A x + Matrix.toEuclideanLin B x‖ := by
          simp [map_add, LinearMap.add_apply]
    _ ≤ ‖Matrix.toEuclideanLin A x‖ + ‖Matrix.toEuclideanLin B x‖ := norm_add_le _ _
    _ ≤ opNorm A * ‖x‖ + opNorm B * ‖x‖ := add_le_add (opNorm_mulVec_le A x) (opNorm_mulVec_le B x)
    _ = (opNorm A + opNorm B) * ‖x‖ := by ring

lemma opNorm_mul_le [DecidableEq n] [DecidableEq k] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := by
  refine opNorm_le_of_mulVec (A * B) (mul_nonneg (opNorm_nonneg A) (opNorm_nonneg B)) fun x => ?_
  have hcomp : Matrix.toEuclideanLin (A * B) x =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
    ext i
    simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]
  rw [hcomp]
  calc ‖Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x)‖
      ≤ opNorm A * ‖Matrix.toEuclideanLin B x‖ := opNorm_mulVec_le A _
    _ ≤ opNorm A * (opNorm B * ‖x‖) :=
        mul_le_mul_of_nonneg_left (opNorm_mulVec_le B x) (opNorm_nonneg A)
    _ = opNorm A * opNorm B * ‖x‖ := by ring

lemma opNorm_one_le [DecidableEq m] : opNorm (1 : Matrix m m ℂ) ≤ 1 :=
  opNorm_le_of_mulVec 1 zero_le_one fun x => by
    have : Matrix.toEuclideanLin (1 : Matrix m m ℂ) x = x := by
      ext i; simp [Matrix.toEuclideanLin_apply]
    rw [this, one_mul]

lemma opNorm_one_eq_one [DecidableEq m] [Nonempty m] : opNorm (1 : Matrix m m ℂ) = 1 := by
  apply le_antisymm opNorm_one_le
  obtain ⟨i₀⟩ := ‹Nonempty m›
  let e : EuclideanSpace ℂ m := EuclideanSpace.single i₀ 1
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_single]
  have h1 : Matrix.toEuclideanLin (1 : Matrix m m ℂ) e = e := by
    ext i; simp [Matrix.toEuclideanLin_apply]
  have := opNorm_mulVec_le (1 : Matrix m m ℂ) e
  rw [h1, he, mul_one] at this
  exact this

lemma euclidean_norm_sq (x : EuclideanSpace ℂ m) :
    ‖x‖ ^ 2 = ∑ i : m, Complex.normSq (x i) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_norm_sq]

lemma euclidean_inner_mulVec [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) (y : EuclideanSpace ℂ m) :
    @inner ℂ _ _ y (Matrix.toEuclideanLin A x) =
      @inner ℂ _ _ (Matrix.toEuclideanLin Aᴴ y) x := by
  have hl : @inner ℂ _ _ y (Matrix.toEuclideanLin A x) =
      ∑ i : m, ∑ j : n, star (y i) * (A i j * x j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ i : m, star (y i) * (A.mulVec x i) = _
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hr : @inner ℂ _ _ (Matrix.toEuclideanLin Aᴴ y) x =
      ∑ i : m, ∑ j : n, star (y i) * (A i j * x j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ j : n, star (Aᴴ.mulVec y j) * x j = _
    simp only [Matrix.mulVec, dotProduct, star_sum, StarMul.star_mul, Matrix.conjTranspose_apply,
      star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hl, hr]

lemma euclidean_inner_self_re (x : EuclideanSpace ℂ m) :
    (@inner ℂ _ _ x x).re = ‖x‖ ^ 2 := by
  rw [euclidean_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i : m, star (x i) * x i).re = _
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => complex_star_mul_self_re (x i)

private lemma opNorm_conjTranspose_le [DecidableEq m] [DecidableEq n] (M : Matrix m n ℂ) :
    opNorm Mᴴ ≤ opNorm M := by
  refine opNorm_le_of_mulVec Mᴴ (opNorm_nonneg M) fun y => ?_
  set x := Matrix.toEuclideanLin Mᴴ y with hx_def
  by_cases hx : ‖x‖ = 0
  · rw [hx]; exact mul_nonneg (opNorm_nonneg M) (norm_nonneg y)
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hsq : ‖x‖ ^ 2 ≤ opNorm M * ‖y‖ * ‖x‖ := by
      calc ‖x‖ ^ 2
          = (@inner ℂ _ _ x x).re := (euclidean_inner_self_re x).symm
        _ = (@inner ℂ _ _ y (Matrix.toEuclideanLin M x)).re := by
              rw [hx_def, ← euclidean_inner_mulVec]
        _ ≤ ‖@inner ℂ _ _ y (Matrix.toEuclideanLin M x)‖ := complex_re_le_norm _
        _ ≤ ‖y‖ * ‖Matrix.toEuclideanLin M x‖ := norm_inner_le_norm _ _
        _ ≤ ‖y‖ * (opNorm M * ‖x‖) := mul_le_mul_of_nonneg_left (opNorm_mulVec_le M x) (norm_nonneg y)
        _ = opNorm M * ‖y‖ * ‖x‖ := by ring
    nlinarith

lemma opNorm_conjTranspose [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    opNorm Aᴴ = opNorm A :=
  le_antisymm (opNorm_conjTranspose_le A) (by simpa [conjTranspose_conjTranspose] using opNorm_conjTranspose_le Aᴴ)

lemma opNorm_unitary_left [DecidableEq m] [DecidableEq n]
    (U : Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) :
    opNorm ((U : Matrix m m ℂ) * A) = opNorm A := by
  have hU_le : opNorm (U : Matrix m m ℂ) ≤ 1 := by
    refine opNorm_le_of_mulVec _ zero_le_one fun x => ?_
    have hsq : ‖Matrix.toEuclideanLin (U : Matrix m m ℂ) x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← euclidean_inner_self_re, ← euclidean_inner_self_re, euclidean_inner_mulVec]
      have hcomp : Matrix.toEuclideanLin (U : Matrix m m ℂ)ᴴ
          (Matrix.toEuclideanLin (U : Matrix m m ℂ) x) = x := by
        ext i
        change ((U : Matrix m m ℂ)ᴴ.mulVec ((U : Matrix m m ℂ).mulVec (x : m → ℂ))) i = x i
        rw [Matrix.mulVec_mulVec, unitary_conjTranspose_mul, Matrix.one_mulVec]
      rw [hcomp]
    nlinarith [norm_nonneg (Matrix.toEuclideanLin (U : Matrix m m ℂ) x), norm_nonneg x]
  have hUs_le : opNorm (U : Matrix m m ℂ)ᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact hU_le
  apply le_antisymm
  · calc opNorm ((U : Matrix m m ℂ) * A) ≤ opNorm (U : Matrix m m ℂ) * opNorm A := opNorm_mul_le _ _
      _ ≤ 1 * opNorm A := mul_le_mul_of_nonneg_right hU_le (opNorm_nonneg A)
      _ = opNorm A := one_mul _
  · have hback : (U : Matrix m m ℂ)ᴴ * ((U : Matrix m m ℂ) * A) = A := by
      rw [← Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.one_mul]
    calc opNorm A = opNorm ((U : Matrix m m ℂ)ᴴ * ((U : Matrix m m ℂ) * A)) := by rw [hback]
      _ ≤ opNorm (U : Matrix m m ℂ)ᴴ * opNorm ((U : Matrix m m ℂ) * A) := opNorm_mul_le _ _
      _ ≤ 1 * opNorm ((U : Matrix m m ℂ) * A) := mul_le_mul_of_nonneg_right hUs_le (opNorm_nonneg _)
      _ = opNorm ((U : Matrix m m ℂ) * A) := one_mul _

lemma opNorm_unitary_right [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (V : Matrix.unitaryGroup n ℂ) :
    opNorm (A * (V : Matrix n n ℂ)) = opNorm A := by
  rw [← opNorm_conjTranspose, conjTranspose_mul,
    opNorm_unitary_left ⟨(V : Matrix n n ℂ)ᴴ, unitary_conjTranspose_mem V⟩,
    opNorm_conjTranspose]

lemma opNorm_diagonal_le [DecidableEq m] (d : m → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i, ‖d i‖ ≤ C) : opNorm (Matrix.diagonal d) ≤ C := by
  refine opNorm_le_of_mulVec _ hC fun x => ?_
  have hsq : ‖Matrix.toEuclideanLin (Matrix.diagonal d) x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [mul_pow, euclidean_norm_sq, euclidean_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change Complex.normSq ((Matrix.diagonal d).mulVec x i) ≤ C ^ 2 * Complex.normSq (x i)
    rw [Matrix.mulVec_diagonal, Complex.normSq_mul, Complex.normSq_eq_norm_sq]
    have hdi : ‖d i‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hd i) 2
    exact mul_le_mul_of_nonneg_right hdi (Complex.normSq_nonneg _)
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (Matrix.diagonal d) x),
    mul_nonneg hC (norm_nonneg x)]

lemma opNorm_diagonal_eq_sup [DecidableEq m] [Nonempty m] (d : m → ℂ) :
    opNorm (Matrix.diagonal d) = Finset.univ.sup' Finset.univ_nonempty (fun i => ‖d i‖) := by
  set S := Finset.univ.sup' Finset.univ_nonempty (fun i => ‖d i‖)
  have hS : 0 ≤ S := by
    obtain ⟨i₀⟩ := ‹Nonempty m›
    exact (norm_nonneg (d i₀)).trans (Finset.le_sup' (fun i => ‖d i‖) (Finset.mem_univ i₀))
  apply le_antisymm
  · exact opNorm_diagonal_le d hS fun i => Finset.le_sup' (fun j => ‖d j‖) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ => ?_
    let e : EuclideanSpace ℂ m := EuclideanSpace.single i 1
    have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_single]
    have hmul : Matrix.toEuclideanLin (Matrix.diagonal d) e = d i • e := by
      ext j
      change (Matrix.diagonal d).mulVec e j = d i * e j
      rw [Matrix.mulVec_diagonal]
      by_cases hij : j = i
      · subst hij; simp [e, EuclideanSpace.single_apply]
      · simp [e, EuclideanSpace.single_apply, hij]
    have := opNorm_mulVec_le (Matrix.diagonal d) e
    rw [hmul, norm_smul, he, mul_one, mul_one] at this
    exact this

lemma opNorm_hermitian_eq_sup_abs_eig [DecidableEq m] [Nonempty m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    opNorm A = Finset.univ.sup' Finset.univ_nonempty (fun i => |hA.eigenvalues i|) := by
  let U := hA.eigenvectorUnitary
  have hspec := hermitian_spectral_eq hA
  calc opNorm A
      = opNorm ((U : Matrix m m ℂ) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
          (U : Matrix m m ℂ)ᴴ) := congrArg opNorm hspec
    _ = opNorm (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) := by
          rw [opNorm_unitary_right _ ⟨_, unitary_conjTranspose_mem U⟩, opNorm_unitary_left U]
    _ = Finset.univ.sup' Finset.univ_nonempty (fun i => ‖(hA.eigenvalues i : ℂ)‖) :=
          opNorm_diagonal_eq_sup _
    _ = Finset.univ.sup' Finset.univ_nonempty (fun i => |hA.eigenvalues i|) := by
          simp [Complex.norm_real, Real.norm_eq_abs]

lemma abs_eig_le_opNorm [DecidableEq m] [Nonempty m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (i : m) :
    |hA.eigenvalues i| ≤ opNorm A := by
  rw [opNorm_hermitian_eq_sup_abs_eig hA]
  exact Finset.le_sup' (fun j => |hA.eigenvalues j|) (Finset.mem_univ i)

lemma hsNorm_unitary_left [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) :
    hsNorm ((U : Matrix m m ℂ) * A) = hsNorm A := by
  have hsq : hsNorm ((U : Matrix m m ℂ) * A) ^ 2 = hsNorm A ^ 2 := by
    rw [hsNorm_sq_eq_trace_re, hsNorm_sq_eq_trace_re, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U : Matrix m m ℂ)ᴴ, unitary_conjTranspose_mul, Matrix.one_mul]
  nlinarith [hsNorm_nonneg ((U : Matrix m m ℂ) * A), hsNorm_nonneg A]

lemma hsNorm_unitary_right [DecidableEq n]
    (A : Matrix m n ℂ) (V : Matrix.unitaryGroup n ℂ) :
    hsNorm (A * (V : Matrix n n ℂ)) = hsNorm A := by
  rw [← hsNorm_conjTranspose, conjTranspose_mul,
    hsNorm_unitary_left ⟨_, unitary_conjTranspose_mem V⟩, hsNorm_conjTranspose]

lemma hsNorm_mul_le_opNorm_hsNorm [DecidableEq k] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    hsNorm (A * B) ≤ opNorm A * hsNorm B := by
  have hsq : hsNorm (A * B) ^ 2 ≤ (opNorm A * hsNorm B) ^ 2 := by
    rw [mul_pow, hsNorm_sq, hsNorm_sq]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun (i : m) (j : n) => Complex.normSq ((A * B) i j))]
    calc ∑ j : n, ∑ i : m, Complex.normSq ((A * B) i j)
        = ∑ j : n, ‖Matrix.toEuclideanLin A ((WithLp.equiv 2 (k → ℂ)).symm (fun r => B r j))‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [euclidean_norm_sq]
            refine Finset.sum_congr rfl fun i _ => ?_
            rfl
      _ ≤ ∑ j : n, (opNorm A * ‖(WithLp.equiv 2 (k → ℂ)).symm (fun r => B r j)‖) ^ 2 := by
            refine Finset.sum_le_sum fun j _ =>
              pow_le_pow_left₀ (norm_nonneg _) (opNorm_mulVec_le A _) 2
      _ = opNorm A ^ 2 * ∑ j : n, ∑ r : k, Complex.normSq (B r j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_pow, euclidean_norm_sq]; rfl
      _ = opNorm A ^ 2 * ∑ r : k, ∑ j : n, Complex.normSq (B r j) := by
            rw [Finset.sum_comm]
  nlinarith [hsNorm_nonneg (A * B), mul_nonneg (opNorm_nonneg A) (hsNorm_nonneg B)]

lemma hsNorm_mul_le_hsNorm_opNorm [DecidableEq k] [DecidableEq n]
    (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    hsNorm (A * B) ≤ hsNorm A * opNorm B := by
  rw [← hsNorm_conjTranspose, conjTranspose_mul]
  calc hsNorm (Bᴴ * Aᴴ) ≤ opNorm Bᴴ * hsNorm Aᴴ := hsNorm_mul_le_opNorm_hsNorm _ _
    _ = opNorm B * hsNorm A := by rw [opNorm_conjTranspose, hsNorm_conjTranspose]
    _ = hsNorm A * opNorm B := mul_comm _ _

lemma opNorm_le_hsNorm [DecidableEq n] (A : Matrix m n ℂ) : opNorm A ≤ hsNorm A := by
  refine opNorm_le_of_mulVec A (hsNorm_nonneg A) fun x => ?_
  have hsq : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ (hsNorm A * ‖x‖) ^ 2 := by
    rw [mul_pow, euclidean_norm_sq, hsNorm_sq, euclidean_norm_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : n => ‖A i j‖) (fun j : n => ‖x j‖)
    calc Complex.normSq (Matrix.toEuclideanLin A x i)
        = ‖∑ j : n, A i j * x j‖ ^ 2 := by
            rw [Complex.normSq_eq_norm_sq]; rfl
      _ ≤ (∑ j : n, ‖A i j‖ * ‖x j‖) ^ 2 := by
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul])
      _ ≤ (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖x j‖ ^ 2) := hcs
      _ = (∑ j : n, Complex.normSq (A i j)) * (∑ j : n, Complex.normSq (x j)) := by
            simp only [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin A x), mul_nonneg (hsNorm_nonneg A) (norm_nonneg x)]

lemma opNorm_kronecker_le [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    opNorm (A ⊗ₖ B) ≤ opNorm A * opNorm B := by
  have h1 : opNorm (A ⊗ₖ (1 : Matrix p p ℂ)) ≤ opNorm A := by
    refine opNorm_le_of_mulVec _ (opNorm_nonneg A) fun x => ?_
    have hsq : ‖Matrix.toEuclideanLin (A ⊗ₖ (1 : Matrix p p ℂ)) x‖ ^ 2 ≤ (opNorm A * ‖x‖) ^ 2 := by
      rw [mul_pow, euclidean_norm_sq, euclidean_norm_sq]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun (i : m) (a : p) => Complex.normSq (Matrix.toEuclideanLin (A ⊗ₖ (1 : Matrix p p ℂ)) x (i, a)))]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun (j : n) (a : p) => Complex.normSq (x (j, a)))]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      let xa : EuclideanSpace ℂ n := (WithLp.equiv 2 (n → ℂ)).symm (fun j => x (j, a))
      calc ∑ i : m, Complex.normSq (Matrix.toEuclideanLin (A ⊗ₖ (1 : Matrix p p ℂ)) x (i, a))
          = ‖Matrix.toEuclideanLin A xa‖ ^ 2 := by
              rw [euclidean_norm_sq]
              refine Finset.sum_congr rfl fun i _ => ?_
              congr 1
              change ∑ jb : n × p, (A i jb.1 * (1 : Matrix p p ℂ) a jb.2) * x jb =
                ∑ j : n, A i j * x (j, a)
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hb; simp [Matrix.one_apply_ne hb.symm]
              · intro ha; exact absurd (Finset.mem_univ a) ha
        _ ≤ (opNorm A * ‖xa‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (opNorm_mulVec_le A xa) 2
        _ = opNorm A ^ 2 * ∑ j : n, Complex.normSq (x (j, a)) := by
              rw [mul_pow, euclidean_norm_sq]; rfl
    nlinarith [norm_nonneg (Matrix.toEuclideanLin (A ⊗ₖ (1 : Matrix p p ℂ)) x),
      mul_nonneg (opNorm_nonneg A) (norm_nonneg x)]
  have h2 : opNorm ((1 : Matrix n n ℂ) ⊗ₖ B) ≤ opNorm B := by
    refine opNorm_le_of_mulVec _ (opNorm_nonneg B) fun x => ?_
    have hsq : ‖Matrix.toEuclideanLin ((1 : Matrix n n ℂ) ⊗ₖ B) x‖ ^ 2 ≤ (opNorm B * ‖x‖) ^ 2 := by
      rw [mul_pow, euclidean_norm_sq, euclidean_norm_sq]
      simp only [Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      let xi : EuclideanSpace ℂ q := (WithLp.equiv 2 (q → ℂ)).symm (fun b => x (i, b))
      calc ∑ a : p, Complex.normSq (Matrix.toEuclideanLin ((1 : Matrix n n ℂ) ⊗ₖ B) x (i, a))
          = ‖Matrix.toEuclideanLin B xi‖ ^ 2 := by
              rw [euclidean_norm_sq]
              refine Finset.sum_congr rfl fun a _ => ?_
              congr 1
              change ∑ jb : n × q, ((1 : Matrix n n ℂ) i jb.1 * B a jb.2) * x jb =
                ∑ b : q, B a b * x (i, b)
              rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
              · simp
              · intro j _ hj; simp [Matrix.one_apply_ne hj.symm]
              · intro hi; exact absurd (Finset.mem_univ i) hi
        _ ≤ (opNorm B * ‖xi‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (opNorm_mulVec_le B xi) 2
        _ = opNorm B ^ 2 * ∑ b : q, Complex.normSq (x (i, b)) := by
              rw [mul_pow, euclidean_norm_sq]; rfl
    nlinarith [norm_nonneg (Matrix.toEuclideanLin ((1 : Matrix n n ℂ) ⊗ₖ B) x),
      mul_nonneg (opNorm_nonneg B) (norm_nonneg x)]
  have hfac : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix p p ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  calc opNorm (A ⊗ₖ B)
      = opNorm ((A ⊗ₖ (1 : Matrix p p ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B)) := congrArg opNorm hfac
    _ ≤ opNorm (A ⊗ₖ (1 : Matrix p p ℂ)) * opNorm ((1 : Matrix n n ℂ) ⊗ₖ B) := opNorm_mul_le _ _
    _ ≤ opNorm A * opNorm B := mul_le_mul h1 h2 (opNorm_nonneg _) (opNorm_nonneg A)

private lemma opNorm_reindex_le [DecidableEq n] {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq n']
    (f₁ : m ≃ m') (f₂ : n ≃ n') (M : Matrix m n ℂ) :
    opNorm (Matrix.reindex f₁ f₂ M) ≤ opNorm M := by
  refine opNorm_le_of_mulVec _ (opNorm_nonneg M) fun x => ?_
  let x' : EuclideanSpace ℂ n := (WithLp.equiv 2 (n → ℂ)).symm (fun j => x (f₂ j))
  have hx' : ‖x'‖ = ‖x‖ := by
    have hsq : ‖x'‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [euclidean_norm_sq, euclidean_norm_sq]
      exact f₂.sum_comp (fun j => Complex.normSq (x j))
    nlinarith [norm_nonneg x', norm_nonneg x]
  have hy : ‖Matrix.toEuclideanLin (Matrix.reindex f₁ f₂ M) x‖ =
      ‖Matrix.toEuclideanLin M x'‖ := by
    have hsq : ‖Matrix.toEuclideanLin (Matrix.reindex f₁ f₂ M) x‖ ^ 2 =
        ‖Matrix.toEuclideanLin M x'‖ ^ 2 := by
      rw [euclidean_norm_sq, euclidean_norm_sq]
      rw [← f₁.sum_comp (fun i => Complex.normSq (Matrix.toEuclideanLin (Matrix.reindex f₁ f₂ M) x i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      change ∑ j : n', M (f₁.symm (f₁ i)) (f₂.symm j) * x j = ∑ j : n, M i j * x (f₂ j)
      simp only [Equiv.symm_apply_apply]
      exact (f₂.sum_comp (fun j => M i (f₂.symm j) * x j)).symm.trans (by simp)
    nlinarith [norm_nonneg (Matrix.toEuclideanLin (Matrix.reindex f₁ f₂ M) x),
      norm_nonneg (Matrix.toEuclideanLin M x')]
  rw [hy, ← hx']
  exact opNorm_mulVec_le M x'

lemma opNorm_reindex [DecidableEq n] {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℂ) :
    opNorm (Matrix.reindex e₁ e₂ A) = opNorm A := by
  refine le_antisymm (opNorm_reindex_le e₁ e₂ A) ?_
  have h := opNorm_reindex_le e₁.symm e₂.symm (Matrix.reindex e₁ e₂ A)
  have hback : Matrix.reindex e₁.symm e₂.symm (Matrix.reindex e₁ e₂ A) = A := by ext i j; simp
  rw [hback] at h
  exact h

/-- Helper: trace of `ρ * A` expanded in `A`'s eigenbasis. -/
lemma trace_posSemidef_mul_hermitian_eq [DecidableEq m]
    {ρ A : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hA : A.IsHermitian) :
    ∃ w : m → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i : m, w i = ρ.trace.re) ∧
      (ρ * A).trace.re = ∑ i : m, w i * hA.eigenvalues i := by
  let U := hA.eigenvectorUnitary
  let σ : Matrix m m ℂ := (U : Matrix m m ℂ)ᴴ * ρ * (U : Matrix m m ℂ)
  have hσ_psd : σ.PosSemidef := posSemidef_conjTranspose_mul_mul hρ (U : Matrix m m ℂ)
  refine ⟨fun i => (σ i i).re, fun i => ?_, ?_, ?_⟩
  · have hi := hσ_psd.2 (Pi.single i 1)
    have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ σ.mulVec (Pi.single i 1) = σ i i := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hval] at hi
    exact (Complex.le_def.mp hi).1
  · have htr : σ.trace = ρ.trace := by
      simp only [σ]
      rw [Matrix.trace_mul_cycle, unitary_mul_conjTranspose, Matrix.one_mul]
    have := congrArg Complex.re htr
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
  · have h1 : (ρ * A).trace = (σ * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).trace := by
      conv_lhs => rw [hermitian_spectral_eq hA]
      calc (ρ * ((U : Matrix m m ℂ) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
              (U : Matrix m m ℂ)ᴴ)).trace
          = ((U : Matrix m m ℂ)ᴴ * (ρ * ((U : Matrix m m ℂ) *
              Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))))).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = (σ * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).trace := by
              simp [σ, Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

lemma abs_trace_posSemidef_mul_hermitian [DecidableEq m] [Nonempty m]
    {ρ A : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) (hA : A.IsHermitian) :
    |(ρ * A).trace.re| ≤ opNorm A := by
  obtain ⟨w, hw_nn, hw_sum, htr⟩ := trace_posSemidef_mul_hermitian_eq hρ hA
  rw [hρ_tr, Complex.one_re] at hw_sum
  rw [htr]
  calc |∑ i : m, w i * hA.eigenvalues i|
      ≤ ∑ i : m, |w i * hA.eigenvalues i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : m, w i * |hA.eigenvalues i| :=
          Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hw_nn i)]
    _ ≤ ∑ i : m, w i * opNorm A :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (abs_eig_le_opNorm hA i) (hw_nn i)
    _ = (∑ i : m, w i) * opNorm A := (Finset.sum_mul _ _ _).symm
    _ = opNorm A := by rw [hw_sum, one_mul]

lemma trace_posSemidef_mul_le_max_eig [DecidableEq m] [Nonempty m]
    {ρ A : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) (hA : A.IsHermitian) :
    (ρ * A).trace.re ≤ Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues := by
  obtain ⟨w, hw_nn, hw_sum, htr⟩ := trace_posSemidef_mul_hermitian_eq hρ hA
  rw [hρ_tr, Complex.one_re] at hw_sum
  rw [htr]
  calc ∑ i : m, w i * hA.eigenvalues i
      ≤ ∑ i : m, w i * Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)) (hw_nn i)
    _ = (∑ i : m, w i) * Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues :=
          (Finset.sum_mul _ _ _).symm
    _ = Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues := by rw [hw_sum, one_mul]

lemma min_eig_le_trace_posSemidef_mul [DecidableEq m] [Nonempty m]
    {ρ A : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) (hA : A.IsHermitian) :
    Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues ≤ (ρ * A).trace.re := by
  obtain ⟨w, hw_nn, hw_sum, htr⟩ := trace_posSemidef_mul_hermitian_eq hρ hA
  rw [hρ_tr, Complex.one_re] at hw_sum
  rw [htr]
  calc Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues
      = (∑ i : m, w i) * Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues := by
          rw [hw_sum, one_mul]
    _ = ∑ i : m, w i * Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues :=
          Finset.sum_mul _ _ _
    _ ≤ ∑ i : m, w i * hA.eigenvalues i :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Finset.inf'_le hA.eigenvalues (Finset.mem_univ i)) (hw_nn i)

end Norms

/-! ### 2. Boltzmann Operators, Partition Function, and Gibbs States -/

section Gibbs

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Boltzmann operator `e^{-t · H}` defined via the matrix exponential. -/
noncomputable def boltzmannOp (H : Matrix m m ℂ) (t : ℝ) : Matrix m m ℂ :=
  NormedSpace.exp ℂ ((-t : ℂ) • H)

/-- Spectral functional calculus of a Hermitian matrix. -/
noncomputable def hermFunc {H : Matrix m m ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) : Matrix m m ℂ :=
  (hH.eigenvectorUnitary : Matrix m m ℂ) *
    Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) *
    (hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ

lemma boltzmannOp_eq_hermFunc {H : Matrix m m ℂ} (hH : H.IsHermitian) (t : ℝ) :
    boltzmannOp H t = hermFunc hH (fun x => Real.exp (-t * x)) := by
  unfold boltzmannOp hermFunc
  let U := hH.eigenvectorUnitary
  have hspec : (-t : ℂ) • H =
      (U : Matrix m m ℂ) * Matrix.diagonal (fun i => ((-t * hH.eigenvalues i : ℝ) : ℂ)) *
      (U : Matrix m m ℂ)ᴴ := by
    conv_lhs => rw [hermitian_spectral_eq hH]
    calc (-t : ℂ) • ((U : Matrix m m ℂ) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
            (U : Matrix m m ℂ)ᴴ)
        = (U : Matrix m m ℂ) * ((-t : ℂ) • Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) *
            (U : Matrix m m ℂ)ᴴ := by
            rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = (U : Matrix m m ℂ) * Matrix.diagonal (fun i => ((-t * hH.eigenvalues i : ℝ) : ℂ)) *
            (U : Matrix m m ℂ)ᴴ := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [Matrix.diagonal_apply_eq]
            · simp [Matrix.diagonal_apply_ne _ hij]
  let u : (Matrix m m ℂ)ˣ :=
    ⟨(U : Matrix m m ℂ), (U : Matrix m m ℂ)ᴴ, unitary_mul_conjTranspose U, unitary_conjTranspose_mul U⟩
  have hconj : (U : Matrix m m ℂ) * Matrix.diagonal (fun i => ((-t * hH.eigenvalues i : ℝ) : ℂ)) *
      (U : Matrix m m ℂ)ᴴ =
      (u : Matrix m m ℂ) * Matrix.diagonal (fun i => ((-t * hH.eigenvalues i : ℝ) : ℂ)) *
      ((u⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) := rfl
  rw [hspec, hconj, Matrix.exp_units_conj, Matrix.exp_diagonal]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    have hfn : (NormedSpace.exp ℂ (fun j : m => ((-t * hH.eigenvalues j : ℝ) : ℂ))) i =
        NormedSpace.exp ℂ ((-t * hH.eigenvalues i : ℝ) : ℂ) :=
      NormedSpace.map_exp ℂ (Pi.evalAlgHom ℂ (fun _ : m => ℂ) i)
        (continuous_apply i) (fun j : m => ((-t * hH.eigenvalues j : ℝ) : ℂ))
    rw [hfn, ← Complex.exp_eq_exp_ℂ]
    exact (Complex.ofReal_exp _).symm
  · simp [Matrix.diagonal_apply_ne _ hij]

lemma boltzmannOp_zero (H : Matrix m m ℂ) : boltzmannOp H 0 = 1 := by
  simp [boltzmannOp]

lemma exp_add_of_commute_matrix {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (h : Commute A B) :
    NormedSpace.exp ℂ (A + B) = NormedSpace.exp ℂ A * NormedSpace.exp ℂ B := by
  letI : SeminormedRing (Matrix m m ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix m m ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix m m ℂ) := Matrix.linftyOpNormedAlgebra
  exact NormedSpace.exp_add_of_commute (𝕂 := ℂ) h

lemma map_exp_matrix {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (L : Matrix m m ℂ →ₗ[ℂ] Matrix p p ℂ)
    (hone : L 1 = 1) (hmul : ∀ A B, L (A * B) = L A * L B) (A : Matrix m m ℂ) :
    NormedSpace.exp ℂ (L A) = L (NormedSpace.exp ℂ A) := by
  letI : SeminormedRing (Matrix m m ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix m m ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix m m ℂ) := Matrix.linftyOpNormedAlgebra
  letI : SeminormedRing (Matrix p p ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix p p ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix p p ℂ) := Matrix.linftyOpNormedAlgebra
  let φ : Matrix m m ℂ →ₐ[ℂ] Matrix p p ℂ :=
    { toFun := L
      map_one' := hone
      map_mul' := hmul
      map_zero' := L.map_zero
      map_add' := L.map_add
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        change L (c • 1) = c • 1
        rw [L.map_smul, hone] }
  exact (NormedSpace.map_exp ℂ φ (LinearMap.continuous_of_finiteDimensional L) A).symm

lemma boltzmannOp_add (H : Matrix m m ℂ) (s t : ℝ) :
    boltzmannOp H (s + t) = boltzmannOp H s * boltzmannOp H t := by
  unfold boltzmannOp
  have hcomm : Commute ((-s : ℂ) • H) ((-t : ℂ) • H) :=
    (Commute.refl H).smul_left _ |>.smul_right _
  have hadd := exp_add_of_commute_matrix hcomm
  rw [← hadd]
  congr 1
  rw [← add_smul]
  push_cast
  ring_nf

lemma boltzmannOp_isHermitian {H : Matrix m m ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (boltzmannOp H t).IsHermitian := by
  rw [boltzmannOp_eq_hermFunc hH, hermFunc]
  apply Matrix.isHermitian_mul_mul_conjTranspose
  exact Matrix.isHermitian_diagonal_iff.mpr fun i => by
    change star ((Real.exp (-t * hH.eigenvalues i) : ℝ) : ℂ) = ((Real.exp (-t * hH.eigenvalues i) : ℝ) : ℂ)
    exact Complex.conj_ofReal _

lemma boltzmannOp_posDef {H : Matrix m m ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (boltzmannOp H t).PosDef := by
  rw [boltzmannOp_eq_hermFunc hH, hermFunc]
  have hd : (Matrix.diagonal (fun i => (Real.exp (-t * hH.eigenvalues i) : ℂ))).PosDef := by
    refine Matrix.posDef_diagonal_iff.mpr fun i => ?_
    exact_mod_cast Real.exp_pos (-t * hH.eigenvalues i)
  exact posDef_mul_mul_conjTranspose_of_unitary hd hH.eigenvectorUnitary

lemma boltzmannOp_kronecker_sum (HL : Matrix m m ℂ) (HR : Matrix n n ℂ) (t : ℝ) :
    boltzmannOp (HL ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ HR) t =
      boltzmannOp HL t ⊗ₖ boltzmannOp HR t := by
  unfold boltzmannOp
  have hcomm : Commute ((-t : ℂ) • (HL ⊗ₖ (1 : Matrix n n ℂ)))
      ((-t : ℂ) • ((1 : Matrix m m ℂ) ⊗ₖ HR)) := by
    refine Commute.smul_left (Commute.smul_right ?_ _) _
    change (HL ⊗ₖ 1) * (1 ⊗ₖ HR) = (1 ⊗ₖ HR) * (HL ⊗ₖ 1)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  rw [smul_add, exp_add_of_commute_matrix hcomm]
  have hL : NormedSpace.exp ℂ ((-t : ℂ) • (HL ⊗ₖ (1 : Matrix n n ℂ))) =
      NormedSpace.exp ℂ ((-t : ℂ) • HL) ⊗ₖ (1 : Matrix n n ℂ) := by
    let φ : Matrix m m ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ :=
      { toFun := fun A => A ⊗ₖ (1 : Matrix n n ℂ)
        map_add' := fun A B => by
          ext ⟨i, a⟩ ⟨j, b⟩; simp [Matrix.kroneckerMap_apply, add_mul]
        map_smul' := fun c A => by
          ext ⟨i, a⟩ ⟨j, b⟩; simp [Matrix.kroneckerMap_apply, mul_assoc] }
    have hcont : Continuous φ := by
      refine continuous_pi fun ⟨i, a⟩ => continuous_pi fun ⟨j, b⟩ => ?_
      change Continuous (fun A : Matrix m m ℂ => A i j * (1 : Matrix n n ℂ) a b)
      exact ((continuous_apply j).comp (continuous_apply i)).mul continuous_const
    have h1 : φ 1 = 1 := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Prod.ext_iff]
      by_cases h1 : i = j <;> by_cases h2 : a = b <;> simp [h1, h2]
    have hm : ∀ A B, φ (A * B) = φ A * φ B := fun A B => by
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hsm : (-t : ℂ) • (HL ⊗ₖ (1 : Matrix n n ℂ)) = φ ((-t : ℂ) • HL) := by
      ext ⟨i, a⟩ ⟨j, b⟩; simp [φ, Matrix.kroneckerMap_apply, mul_assoc]
    rw [hsm, map_exp_matrix φ h1 hm]; rfl
  have hR : NormedSpace.exp ℂ ((-t : ℂ) • ((1 : Matrix m m ℂ) ⊗ₖ HR)) =
      (1 : Matrix m m ℂ) ⊗ₖ NormedSpace.exp ℂ ((-t : ℂ) • HR) := by
    let ψ : Matrix n n ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ :=
      { toFun := fun B => (1 : Matrix m m ℂ) ⊗ₖ B
        map_add' := fun A B => by
          ext ⟨i, a⟩ ⟨j, b⟩; simp [Matrix.kroneckerMap_apply, mul_add]
        map_smul' := fun c A => by
          ext ⟨i, a⟩ ⟨j, b⟩; simp [Matrix.kroneckerMap_apply]; ring }
    have hcont : Continuous ψ := by
      refine continuous_pi fun ⟨i, a⟩ => continuous_pi fun ⟨j, b⟩ => ?_
      change Continuous (fun B : Matrix n n ℂ => (1 : Matrix m m ℂ) i j * B a b)
      exact continuous_const.mul ((continuous_apply b).comp (continuous_apply a))
    have h1 : ψ 1 = 1 := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Prod.ext_iff]
      by_cases h1 : i = j <;> by_cases h2 : a = b <;> simp [h1, h2]
    have hm : ∀ A B, ψ (A * B) = ψ A * ψ B := fun A B => by
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hsm : (-t : ℂ) • ((1 : Matrix m m ℂ) ⊗ₖ HR) = ψ ((-t : ℂ) • HR) := by
      ext ⟨i, a⟩ ⟨j, b⟩; simp [ψ, Matrix.kroneckerMap_apply]; ring
    rw [hsm, map_exp_matrix ψ h1 hm]; rfl
  rw [hL, hR, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Partition function `Z_β(H) = Re Tr(e^{-β · H})`. -/
noncomputable def Z_beta (H : Matrix m m ℂ) (β : ℝ) : ℝ :=
  (boltzmannOp H β).trace.re

/-- Boltzmann half-operator `A_β = e^{-β · H / 2}`. -/
noncomputable def A_beta (H : Matrix m m ℂ) (β : ℝ) : Matrix m m ℂ :=
  boltzmannOp H (β / 2)

/-- Thermal Gibbs density state `ρ_β = e^{-β · H} / Z_β(H)`. -/
noncomputable def gibbsState (H : Matrix m m ℂ) (β : ℝ) : Matrix m m ℂ :=
  ((Z_beta H β : ℂ)⁻¹) • boltzmannOp H β

lemma Z_beta_eq_sum_exp {H : Matrix m m ℂ} (hH : H.IsHermitian) (β : ℝ) :
    Z_beta H β = ∑ i : m, Real.exp (-β * hH.eigenvalues i) := by
  unfold Z_beta
  rw [boltzmannOp_eq_hermFunc hH, hermFunc, Matrix.trace_mul_cycle,
    unitary_conjTranspose_mul, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Complex.re_sum,
    Complex.ofReal_re]

lemma Z_beta_pos [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < Z_beta H β := by
  rw [Z_beta_eq_sum_exp hH]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

lemma Z_beta_trace_eq {H : Matrix m m ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (boltzmannOp H β).trace = (Z_beta H β : ℂ) := by
  apply Complex.ext
  · rfl
  · exact hermitian_trace_im_zero (boltzmannOp_isHermitian hH β)

lemma hsNorm_A_beta_sq {H : Matrix m m ℂ} (hH : H.IsHermitian) (β : ℝ) :
    hsNorm (A_beta H β) ^ 2 = Z_beta H β := by
  unfold A_beta Z_beta
  rw [hsNorm_sq_eq_trace_re, (boltzmannOp_isHermitian hH (β / 2)).eq, ← boltzmannOp_add]
  ring_nf

lemma hsNorm_boltzmannOp_half_sq {H : Matrix m m ℂ} (hH : H.IsHermitian) (t : ℝ) :
    hsNorm (boltzmannOp H t) ^ 2 = Z_beta H (2 * t) := by
  unfold Z_beta
  rw [hsNorm_sq_eq_trace_re, (boltzmannOp_isHermitian hH t).eq, ← boltzmannOp_add]
  ring_nf

lemma Z_beta_kronecker_sum {HL : Matrix m m ℂ} {HR : Matrix n n ℂ}
    (hHL : HL.IsHermitian) (hHR : HR.IsHermitian) (β : ℝ) :
    Z_beta (HL ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ HR) β =
      Z_beta HL β * Z_beta HR β := by
  unfold Z_beta
  rw [boltzmannOp_kronecker_sum, Matrix.trace_kronecker, Z_beta_trace_eq hHL β,
    Z_beta_trace_eq hHR β]
  simp [Z_beta]

lemma gibbsState_posDef [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (gibbsState H β).PosDef := by
  unfold gibbsState
  have hpos : 0 < Z_beta H β := Z_beta_pos hH β
  have hb := boltzmannOp_posDef hH β
  have hcast : ((Z_beta H β : ℂ)⁻¹) = (((Z_beta H β)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hb.1.eq]; simp, fun x hx => ?_⟩
  have hmul : ((((Z_beta H β)⁻¹ : ℝ) : ℂ) • boltzmannOp H β).mulVec x =
      (((Z_beta H β)⁻¹ : ℝ) : ℂ) • (boltzmannOp H β).mulVec x := by
    ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hmul, dotProduct_smul, smul_eq_mul]
  have hbx := Complex.lt_def.mp (hb.2 x hx)
  rw [Complex.lt_def]
  constructor
  · simp [Complex.mul_re]; exact mul_pos (inv_pos.mpr hpos) hbx.1
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [← hbx.2]; simp

lemma gibbsState_trace [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (gibbsState H β).trace = 1 := by
  unfold gibbsState
  rw [Matrix.trace_smul, smul_eq_mul, Z_beta_trace_eq hH β]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Z_beta_pos hH β).ne')

lemma hermFunc_mul {H : Matrix m m ℂ} (hH : H.IsHermitian) (f g : ℝ → ℝ) :
    hermFunc hH f * hermFunc hH g = hermFunc hH (fun x => f x * g x) := by
  unfold hermFunc
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ, unitary_conjTranspose_mul,
    Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij]

lemma hermFunc_isHermitian {H : Matrix m m ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    (hermFunc hH f).IsHermitian := by
  unfold hermFunc
  apply Matrix.isHermitian_mul_mul_conjTranspose
  exact Matrix.isHermitian_diagonal_iff.mpr fun i => by simp [isSelfAdjoint_iff]

lemma hermFunc_smul {H : Matrix m m ℂ} (hH : H.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    (c : ℂ) • hermFunc hH f = hermFunc hH (fun x => c * f x) := by
  unfold hermFunc
  calc (c : ℂ) • ((hH.eigenvectorUnitary : Matrix m m ℂ) *
          Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) *
          (hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ)
      = (hH.eigenvectorUnitary : Matrix m m ℂ) *
          ((c : ℂ) • Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ))) *
          (hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    _ = _ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp
          · simp [Matrix.diagonal_apply_ne _ hij]

end Gibbs

/-! ### 3. Bipartite Rearrangement and Purified Gibbs Marginal -/

section Purified

variable {IL IR : Type*}

/-- Bipartite rearrangement (vectorization across `L L̄ | R R̄`):
    maps `M : Matrix (IL × IR) (IL × IR) ℂ` to `C : Matrix (IL × IL) (IR × IR) ℂ`
    with `C (iL, jL) (iR, jR) = M (iL, iR) (jL, jR)`. -/
def bipartiteRearrange (M : Matrix (IL × IR) (IL × IR) ℂ) : Matrix (IL × IL) (IR × IR) ℂ :=
  fun (iL, jL) (iR, jR) => M (iL, iR) (jL, jR)

@[simp] lemma bipartiteRearrange_kronecker (A : Matrix IL IL ℂ) (B : Matrix IR IR ℂ)
    (iL jL : IL) (iR jR : IR) :
    bipartiteRearrange (A ⊗ₖ B) (iL, jL) (iR, jR) = A iL jL * B iR jR := rfl

lemma bipartiteRearrange_add (M N : Matrix (IL × IR) (IL × IR) ℂ) :
    bipartiteRearrange (M + N) = bipartiteRearrange M + bipartiteRearrange N := rfl

lemma bipartiteRearrange_smul (c : ℂ) (M : Matrix (IL × IR) (IL × IR) ℂ) :
    bipartiteRearrange (c • M) = c • bipartiteRearrange M := rfl

lemma hsNorm_bipartiteRearrange [Fintype IL] [Fintype IR]
    (M : Matrix (IL × IR) (IL × IR) ℂ) :
    hsNorm (bipartiteRearrange M) = hsNorm M := by
  have hsq : hsNorm (bipartiteRearrange M) ^ 2 = hsNorm M ^ 2 := by
    rw [hsNorm_sq, hsNorm_sq]
    simp only [Fintype.sum_prod_type, bipartiteRearrange]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  nlinarith [hsNorm_nonneg (bipartiteRearrange M), hsNorm_nonneg M]

/-- Reduced purified Gibbs density matrix `ρ_{L L̄}` on `H_L ⊗ H_L̄`. -/
noncomputable def purifiedMarginalLL [Fintype IL] [DecidableEq IL] [Fintype IR] [DecidableEq IR]
    (H : Matrix (IL × IR) (IL × IR) ℂ) (β : ℝ) : Matrix (IL × IL) (IL × IL) ℂ :=
  ((Z_beta H β : ℂ)⁻¹) • (bipartiteRearrange (A_beta H β) * (bipartiteRearrange (A_beta H β))ᴴ)

lemma purifiedMarginalLL_isHermitian [Fintype IL] [DecidableEq IL] [Fintype IR] [DecidableEq IR]
    (H : Matrix (IL × IR) (IL × IR) ℂ) (β : ℝ) :
    (purifiedMarginalLL H β).IsHermitian := by
  unfold purifiedMarginalLL
  have hmul := Matrix.isHermitian_mul_conjTranspose_self (bipartiteRearrange (A_beta H β))
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hmul.eq]
  simp

lemma purifiedMarginalLL_posSemidef [Fintype IL] [DecidableEq IL] [Nonempty IL]
    [Fintype IR] [DecidableEq IR] [Nonempty IR]
    {H : Matrix (IL × IR) (IL × IR) ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (purifiedMarginalLL H β).PosSemidef := by
  unfold purifiedMarginalLL
  have hcast : ((Z_beta H β : ℂ)⁻¹) = (((Z_beta H β)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  exact posSemidef_smul_real_nonneg
    (Matrix.posSemidef_self_mul_conjTranspose _) (inv_nonneg.mpr (Z_beta_pos hH β).le)

lemma purifiedMarginalLL_trace [Fintype IL] [DecidableEq IL] [Nonempty IL]
    [Fintype IR] [DecidableEq IR] [Nonempty IR]
    {H : Matrix (IL × IR) (IL × IR) ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (purifiedMarginalLL H β).trace = 1 := by
  unfold purifiedMarginalLL
  have hpos : 0 < Z_beta H β := Z_beta_pos hH β
  rw [Matrix.trace_smul, smul_eq_mul]
  have hre : (bipartiteRearrange (A_beta H β) * (bipartiteRearrange (A_beta H β))ᴴ).trace =
      (Z_beta H β : ℂ) := by
    apply Complex.ext
    · rw [← hsNorm_sq_eq_trace_mul_conj_re, hsNorm_bipartiteRearrange, hsNorm_A_beta_sq hH β]
      simp
    · exact hermitian_trace_im_zero (Matrix.isHermitian_mul_conjTranspose_self _)
  rw [hre]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')

end Purified

/-! ### 4. Classical & Quantum Rényi Entropies, Monotonicity, and Klein's Inequality -/

section Entropy

variable {m : Type*} [Fintype m]

/-- Classical Rényi entropy `S_α(p)` (base `e`) for `α ∈ (0, ∞)`. -/
noncomputable def renyiEntropy (α : ℝ) (p : m → ℝ) : ℝ :=
  if α = 1 then
    -∑ i : m, if p i = 0 then 0 else p i * Real.log (p i)
  else
    Real.log (∑ i : m, (p i) ^ α) / (1 - α)

/-- Classical min-entropy `S_∞(p) = -log(max_i p_i)`. -/
noncomputable def minEntropy [Nonempty m] (p : m → ℝ) : ℝ :=
  -Real.log (Finset.univ.sup' Finset.univ_nonempty p)

lemma renyiEntropy_half (p : m → ℝ) :
    renyiEntropy (1 / 2) p = 2 * Real.log (∑ i : m, Real.sqrt (p i)) := by
  unfold renyiEntropy
  rw [if_neg (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  simp_rw [← Real.sqrt_eq_rpow]
  ring

/-- Convexity of `x ↦ x^q` on `[0, ∞)` for `q ≥ 1`. -/
lemma my_convexOn_rpow {q : ℝ} (hq : 1 ≤ q) : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x => x ^ q) :=
  convexOn_rpow hq

/-- Rank upper bound: if `p` is supported on at most `R` points, `S_α(p) ≤ log R` for `α > 0`. -/
lemma renyiEntropy_le_log_support_card {α : ℝ} (hα : 0 < α) {p : m → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : m, p i = 1)
    {S : Finset m} (hsupp : ∀ i, i ∉ S → p i = 0) :
    renyiEntropy α p ≤ Real.log (S.card : ℝ) := by
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : ∑ i : m, p i = 0 := Finset.sum_eq_zero fun i _ => hsupp i (by simp [h])
    linarith
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hsum_S : ∑ i ∈ S, p i = 1 := by
    rw [← hp_sum]
    exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hsupp i hi)
  unfold renyiEntropy
  split_ifs with h1
  · have hkl : ∑ i ∈ S, (if p i = 0 then 0 else p i * Real.log (1 / ((S.card : ℝ) * p i))) ≤ 0 := by
      have hterm : ∀ i ∈ S, (if p i = 0 then 0 else p i * Real.log (1 / ((S.card : ℝ) * p i))) ≤
          1 / (S.card : ℝ) - p i := by
        intro i _
        by_cases hpi : p i = 0
        · simp [hpi]
        · rw [if_neg hpi]
          have hpos : 0 < p i := lt_of_le_of_ne (hp_nonneg i) (Ne.symm hpi)
          have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hcard_pos hpos))
          have hm := mul_le_mul_of_nonneg_left hlog hpos.le
          have hsimp : p i * (1 / ((S.card : ℝ) * p i) - 1) = 1 / (S.card : ℝ) - p i := by
            have hp0 : p i ≠ 0 := hpos.ne'
            have hc0 : (S.card : ℝ) ≠ 0 := hcard_pos.ne'
            field_simp [hp0, hc0]; ring
          linarith
      calc ∑ i ∈ S, (if p i = 0 then 0 else p i * Real.log (1 / ((S.card : ℝ) * p i)))
          ≤ ∑ i ∈ S, (1 / (S.card : ℝ) - p i) := Finset.sum_le_sum hterm
        _ = (∑ _i ∈ S, 1 / (S.card : ℝ)) - ∑ i ∈ S, p i := by rw [Finset.sum_sub_distrib]
        _ = 1 - 1 := by rw [Finset.sum_const, nsmul_eq_mul, hsum_S]; field_simp [hcard_pos.ne']
        _ = 0 := sub_self _
    have hrew : -∑ i : m, (if p i = 0 then 0 else p i * Real.log (p i)) =
        Real.log (S.card : ℝ) +
          ∑ i ∈ S, (if p i = 0 then 0 else p i * Real.log (1 / ((S.card : ℝ) * p i))) := by
      have hsub : ∑ i : m, (if p i = 0 then 0 else p i * Real.log (p i)) =
          ∑ i ∈ S, (if p i = 0 then 0 else p i * Real.log (p i)) :=
        (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hsupp i hi]).symm
      have hls : Real.log (S.card : ℝ) = ∑ i ∈ S, p i * Real.log (S.card : ℝ) := by
        rw [← Finset.sum_mul, hsum_S, one_mul]
      rw [hsub, hls, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hpi : p i = 0
      · simp [hpi]
      · rw [if_neg hpi, if_neg hpi]
        have hpos : 0 < p i := lt_of_le_of_ne (hp_nonneg i) (Ne.symm hpi)
        rw [one_div, Real.log_inv, Real.log_mul hcard_pos.ne' hpos.ne']
        ring
    linarith
  · have hsum_rpow : ∑ i : m, (p i) ^ α = ∑ i ∈ S, (p i) ^ α :=
      (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by
        rw [hsupp i hi, Real.zero_rpow hα.ne']).symm
    rw [hsum_rpow]
    have hpos_sum : 0 < ∑ i ∈ S, (p i) ^ α := by
      have ⟨i₀, hi₀⟩ : ∃ i ∈ S, 0 < p i := by
        by_contra h
        push_neg at h
        have : ∑ i ∈ S, p i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (h i hi) (hp_nonneg i)
        linarith
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi₀.2 α)
        (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hp_nonneg i) α) hi₀.1)
    by_cases hlt : α < 1
    · have hj := (Real.concaveOn_rpow hα.le hlt.le).le_map_sum
        (t := S) (w := fun _ => (S.card : ℝ)⁻¹) (p := p)
        (fun _ _ => inv_nonneg.mpr hcard_pos.le)
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
        (fun i _ => hp_nonneg i)
      simp only [smul_eq_mul, ← Finset.mul_sum, hsum_S, mul_one] at hj
      have hbd : ∑ i ∈ S, (p i) ^ α ≤ (S.card : ℝ) ^ (1 - α) := by
        have h1' := mul_le_mul_of_nonneg_left hj hcard_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at h1'
        refine h1'.trans_eq ?_
        rw [Real.inv_rpow hcard_pos.le, ← Real.rpow_neg hcard_pos.le]
        conv_lhs => arg 1; rw [← Real.rpow_one (S.card : ℝ)]
        rw [← Real.rpow_add hcard_pos, sub_eq_add_neg]
      have hlog := Real.log_le_log hpos_sum hbd
      rw [Real.log_rpow hcard_pos] at hlog
      exact (div_le_iff₀ (sub_pos.mpr hlt)).mpr (by linarith)
    · have hgt : 1 < α := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h1)
      have hj := (convexOn_rpow hgt.le).map_sum_le
        (t := S) (w := fun _ => (S.card : ℝ)⁻¹) (p := p)
        (fun _ _ => inv_nonneg.mpr hcard_pos.le)
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
        (fun i _ => hp_nonneg i)
      simp only [smul_eq_mul, ← Finset.mul_sum, hsum_S, mul_one] at hj
      have hbd : (S.card : ℝ) ^ (1 - α) ≤ ∑ i ∈ S, (p i) ^ α := by
        have h1' := mul_le_mul_of_nonneg_left hj hcard_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at h1'
        refine le_trans ?_ h1'
        apply le_of_eq
        rw [Real.inv_rpow hcard_pos.le, ← Real.rpow_neg hcard_pos.le]
        conv_rhs => arg 1; rw [← Real.rpow_one (S.card : ℝ)]
        rw [← Real.rpow_add hcard_pos, sub_eq_add_neg]
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hcard_pos _) hbd
      rw [Real.log_rpow hcard_pos] at hlog
      rw [div_le_iff_of_neg (sub_neg.mpr hgt)]
      linarith

/-- Min-entropy is always bounded above by `S_α` for every `α > 0`. -/
lemma minEntropy_le_renyiEntropy [Nonempty m] {α : ℝ} (hα : 0 < α) {p : m → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : m, p i = 1) :
    minEntropy p ≤ renyiEntropy α p := by
  set pmax := Finset.univ.sup' Finset.univ_nonempty p
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
  have hpmax_pos : 0 < pmax := by
    by_contra h
    push_neg at h
    have : ∑ i : m, p i = 0 := Finset.sum_eq_zero fun i _ =>
      le_antisymm ((Finset.le_sup' p (Finset.mem_univ i)).trans h) (hp_nonneg i)
    linarith
  unfold minEntropy renyiEntropy
  split_ifs with h1
  · rw [neg_le_neg_iff]
    have hlog_eq : Real.log pmax = ∑ i : m, p i * Real.log pmax := by
      rw [← Finset.sum_mul, hp_sum, one_mul]
    rw [hlog_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hpi : p i = 0
    · simp [hpi]
    · rw [if_neg hpi]
      have hpos : 0 < p i := lt_of_le_of_ne (hp_nonneg i) (Ne.symm hpi)
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log hpos (Finset.le_sup' p (Finset.mem_univ i))) hpos.le
  · by_cases hlt : α < 1
    · have hbd : pmax ^ (α - 1) ≤ ∑ i : m, (p i) ^ α := by
        calc pmax ^ (α - 1) = (∑ i : m, p i) * pmax ^ (α - 1) := by rw [hp_sum, one_mul]
          _ = ∑ i : m, p i * pmax ^ (α - 1) := Finset.sum_mul _ _ _
          _ ≤ ∑ i : m, (p i) ^ α := Finset.sum_le_sum fun i _ => by
                by_cases hpi : p i = 0
                · simp [hpi, Real.zero_rpow hα.ne']
                · have hpos : 0 < p i := lt_of_le_of_ne (hp_nonneg i) (Ne.symm hpi)
                  have hle : p i ≤ pmax := Finset.le_sup' p (Finset.mem_univ i)
                  have hpow : pmax ^ (α - 1) ≤ (p i) ^ (α - 1) :=
                    Real.rpow_le_rpow_of_nonpos hpos hle (sub_nonpos.mpr hlt.le)
                  calc p i * pmax ^ (α - 1) ≤ p i * (p i) ^ (α - 1) :=
                        mul_le_mul_of_nonneg_left hpow hpos.le
                    _ = (p i) ^ α := by
                        conv_lhs => arg 1; rw [← Real.rpow_one (p i)]
                        rw [← Real.rpow_add hpos]; ring_nf
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hpmax_pos _) hbd
      rw [Real.log_rpow hpmax_pos] at hlog
      rw [le_div_iff₀ (sub_pos.mpr hlt)]
      linarith
    · have hgt : 1 < α := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h1)
      have hsum_pos : 0 < ∑ i : m, (p i) ^ α := by
        have h1' : (p imax) ^ α ≤ ∑ i : m, (p i) ^ α :=
          Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hp_nonneg i) α) (Finset.mem_univ imax)
        have heq_m : pmax = p imax := himax
        exact lt_of_lt_of_le (Real.rpow_pos_of_pos (heq_m ▸ hpmax_pos) α) h1'
      have hbd : ∑ i : m, (p i) ^ α ≤ pmax ^ (α - 1) := by
        calc ∑ i : m, (p i) ^ α
            ≤ ∑ i : m, p i * pmax ^ (α - 1) := Finset.sum_le_sum fun i _ => by
                by_cases hpi : p i = 0
                · simp [hpi, Real.zero_rpow hα.ne']
                · have hpos : 0 < p i := lt_of_le_of_ne (hp_nonneg i) (Ne.symm hpi)
                  have hle : p i ≤ pmax := Finset.le_sup' p (Finset.mem_univ i)
                  have hpow : (p i) ^ (α - 1) ≤ pmax ^ (α - 1) :=
                    Real.rpow_le_rpow hpos.le hle (sub_pos.mpr hgt).le
                  calc (p i) ^ α = p i * (p i) ^ (α - 1) := by
                        conv_rhs => arg 1; rw [← Real.rpow_one (p i)]
                        rw [← Real.rpow_add hpos]; ring_nf
                    _ ≤ p i * pmax ^ (α - 1) := mul_le_mul_of_nonneg_left hpow hpos.le
          _ = (∑ i : m, p i) * pmax ^ (α - 1) := (Finset.sum_mul _ _ _).symm
          _ = pmax ^ (α - 1) := by rw [hp_sum, one_mul]
      have hlog := Real.log_le_log hsum_pos hbd
      rw [Real.log_rpow hpmax_pos] at hlog
      rw [le_div_iff_of_neg (sub_neg.mpr hgt)]
      linarith

/-- High-order comparison: for `α > 1`, `S_α(p) ≤ (α / (α - 1)) * S_∞(p)`. -/
lemma renyiEntropy_le_minEntropy_scaled [Nonempty m] {α : ℝ} (hα : 1 < α) {p : m → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : m, p i = 1) :
    renyiEntropy α p ≤ (α / (α - 1)) * minEntropy p := by
  set pmax := Finset.univ.sup' Finset.univ_nonempty p
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
  have hpmax_pos : 0 < pmax := by
    by_contra h
    push_neg at h
    have : ∑ i : m, p i = 0 := Finset.sum_eq_zero fun i _ =>
      le_antisymm ((Finset.le_sup' p (Finset.mem_univ i)).trans h) (hp_nonneg i)
    linarith
  unfold renyiEntropy minEntropy
  rw [if_neg hα.ne']
  have hge : pmax ^ α ≤ ∑ i : m, (p i) ^ α := by
    have heq : pmax = p imax := himax
    rw [heq]
    exact Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hp_nonneg i) α) (Finset.mem_univ imax)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hpmax_pos α) hge
  rw [Real.log_rpow hpmax_pos] at hlog
  have hneg : 1 - α < 0 := sub_neg.mpr hα
  have hpos : 0 < α - 1 := sub_pos.mpr hα
  rw [div_le_iff_of_neg hneg]
  have hrhs : α / (α - 1) * -Real.log pmax * (1 - α) = α * Real.log pmax := by
    field_simp [hpos.ne']; ring
  linarith

/-- Full Rényi monotonicity on `(0, ∞)`: `0 < α ≤ β → S_β(p) ≤ S_α(p)`. -/
lemma renyiEntropy_antitone {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {p : m → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : m, p i = 1) :
    renyiEntropy β p ≤ renyiEntropy α p := by
  by_cases heq : α = β
  · subst heq; exact le_rfl
  have hlt : α < β := lt_of_le_of_ne hαβ heq
  have hβ : 0 < β := hα.trans hlt
  have hpos_i : ∃ i₀ : m, 0 < p i₀ := by
    by_contra h
    push_neg at h
    have : ∑ i : m, p i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hp_nonneg i)
    linarith
  have hsum_pos : ∀ r : ℝ, 0 < r → 0 < ∑ i : m, (p i) ^ r := fun r hr => by
    obtain ⟨i₀, hi₀⟩ := hpos_i
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi₀ r)
      (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hp_nonneg i) r) (Finset.mem_univ i₀))
  have hkl_one : ∀ r : ℝ, 0 < r →
      (1 - r) * (-∑ i : m, if p i = 0 then 0 else p i * Real.log (p i)) -
        Real.log (∑ i : m, (p i) ^ r) ≤ 0 := by
    intro r hr
    set Z := ∑ i : m, (p i) ^ r
    have hZ : 0 < Z := hsum_pos r hr
    have hbound : ∑ i : m, (if p i = 0 then 0 else p i * Real.log ((p i) ^ r / (Z * p i))) ≤ 0 := by
      calc ∑ i : m, (if p i = 0 then 0 else p i * Real.log ((p i) ^ r / (Z * p i)))
          ≤ ∑ i : m, ((p i) ^ r / Z - p i) := Finset.sum_le_sum fun i _ => by
              by_cases hpi : p i = 0
              · simp [hpi, Real.zero_rpow hr.ne']
              · rw [if_neg hpi]
                have hpos : 0 < p i := lt_of_le_of_ne (hp_nonneg i) (Ne.symm hpi)
                have hlog := Real.log_le_sub_one_of_pos
                  (div_pos (Real.rpow_pos_of_pos hpos r) (mul_pos hZ hpos))
                have hm := mul_le_mul_of_nonneg_left hlog hpos.le
                have hs : p i * ((p i) ^ r / (Z * p i) - 1) = (p i) ^ r / Z - p i := by
                  have hp0 : p i ≠ 0 := hpos.ne'
                  have hZ0 : Z ≠ 0 := hZ.ne'
                  field_simp [hp0, hZ0]
                  ring
                linarith
        _ = (∑ i : m, (p i) ^ r) / Z - ∑ i : m, p i := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_div]
        _ = 1 - 1 := by rw [div_self hZ.ne', hp_sum]
        _ = 0 := sub_self _
    have hrew : ∑ i : m, (if p i = 0 then 0 else p i * Real.log ((p i) ^ r / (Z * p i))) =
        (1 - r) * (-∑ i : m, if p i = 0 then 0 else p i * Real.log (p i)) - Real.log Z := by
      have hlogZ : Real.log Z = ∑ i : m, p i * Real.log Z := by
        rw [← Finset.sum_mul, hp_sum, one_mul]
      have hmul_sum : (1 - r) * (-∑ i : m, if p i = 0 then 0 else p i * Real.log (p i)) =
          ∑ i : m, (1 - r) * -(if p i = 0 then 0 else p i * Real.log (p i)) := by
        rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      rw [hlogZ, hmul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hpi : p i = 0
      · simp [hpi]
      · rw [if_neg hpi, if_neg hpi]
        have hpos : 0 < p i := lt_of_le_of_ne (hp_nonneg i) (Ne.symm hpi)
        rw [Real.log_div (Real.rpow_pos_of_pos hpos r).ne' (mul_pos hZ hpos).ne',
            Real.log_rpow hpos, Real.log_mul hZ.ne' hpos.ne']
        ring
    linarith
  have h_le_one : ∀ r : ℝ, 0 < r → r < 1 → renyiEntropy 1 p ≤ renyiEntropy r p := by
    intro r hr hrt
    unfold renyiEntropy
    rw [if_pos rfl, if_neg hrt.ne, le_div_iff₀ (sub_pos.mpr hrt)]
    linarith [hkl_one r hr]
  have h_one_le : ∀ r : ℝ, 1 < r → renyiEntropy r p ≤ renyiEntropy 1 p := by
    intro r hr
    unfold renyiEntropy
    rw [if_pos rfl, if_neg hr.ne', div_le_iff_of_neg (sub_neg.mpr hr)]
    linarith [hkl_one r (by linarith)]
  by_cases hα1 : α = 1
  · subst hα1; exact h_one_le β hlt
  by_cases hβ1 : β = 1
  · subst hβ1; exact h_le_one α hα hlt
  by_cases hsplit : α < 1 ∧ 1 < β
  · exact (h_one_le β hsplit.2).trans (h_le_one α hα hsplit.1)
  unfold renyiEntropy
  rw [if_neg hα1, if_neg hβ1]
  have hZa := hsum_pos α hα
  have hZb := hsum_pos β hβ
  by_cases hsub : β < 1
  · set q := (1 - α) / (1 - β)
    have hq_gt : 1 < q := (one_lt_div (sub_pos.mpr hsub)).mpr (by linarith)
    have hj := (convexOn_rpow hq_gt.le).map_sum_le
      (t := Finset.univ) (w := p) (p := fun i => (p i) ^ (β - 1))
      (fun i _ => hp_nonneg i) hp_sum
      (fun i _ => Real.rpow_nonneg (hp_nonneg i) _)
    have hlhs : ∑ i : m, p i * (p i) ^ (β - 1) = ∑ i : m, (p i) ^ β :=
      Finset.sum_congr rfl fun i _ => by
        by_cases hpi : p i = 0
        · simp [hpi, Real.zero_rpow hβ.ne']
        · have hpos : 0 < p i := lt_of_le_of_ne (hp_nonneg i) (Ne.symm hpi)
          conv_lhs => arg 1; rw [← Real.rpow_one (p i)]
          rw [← Real.rpow_add hpos]; ring_nf
    have hrhs : ∑ i : m, p i * ((p i) ^ (β - 1)) ^ q = ∑ i : m, (p i) ^ α :=
      Finset.sum_congr rfl fun i _ => by
        by_cases hpi : p i = 0
        · simp [hpi, Real.zero_rpow hα.ne']
        · have hpos : 0 < p i := lt_of_le_of_ne (hp_nonneg i) (Ne.symm hpi)
          rw [← Real.rpow_mul hpos.le]
          conv_lhs => arg 1; rw [← Real.rpow_one (p i)]
          rw [← Real.rpow_add hpos]
          congr 1
          have h1b : (1 - β) ≠ 0 := (sub_pos.mpr hsub).ne'
          simp only [q]; field_simp [h1b]; ring
    simp only [smul_eq_mul] at hj
    rw [hlhs, hrhs] at hj
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hZb q) hj
    rw [Real.log_rpow hZb] at hlog
    rw [div_le_div_iff₀ (sub_pos.mpr hsub) (sub_pos.mpr (hlt.trans hsub))]
    have hmul := mul_le_mul_of_nonneg_right hlog (sub_pos.mpr hsub).le
    have hqeq : q * Real.log (∑ i : m, (p i) ^ β) * (1 - β) =
        (1 - α) * Real.log (∑ i : m, (p i) ^ β) := by
      have h1b : (1 - β) ≠ 0 := (sub_pos.mpr hsub).ne'
      simp only [q]; field_simp [h1b]
    linarith
  · have hα_gt : 1 < α := by
      by_contra h
      exact hsplit ⟨lt_of_le_of_ne (not_lt.mp h) hα1, lt_of_le_of_ne (not_lt.mp hsub) (Ne.symm hβ1)⟩
    have hβ_gt : 1 < β := hα_gt.trans hlt
    set q := (β - 1) / (α - 1)
    have hq_gt : 1 < q := (one_lt_div (sub_pos.mpr hα_gt)).mpr (by linarith)
    have hj := (convexOn_rpow hq_gt.le).map_sum_le
      (t := Finset.univ) (w := p) (p := fun i => (p i) ^ (α - 1))
      (fun i _ => hp_nonneg i) hp_sum
      (fun i _ => Real.rpow_nonneg (hp_nonneg i) _)
    have hlhs : ∑ i : m, p i * (p i) ^ (α - 1) = ∑ i : m, (p i) ^ α :=
      Finset.sum_congr rfl fun i _ => by
        by_cases hpi : p i = 0
        · simp [hpi, Real.zero_rpow hα.ne']
        · have hpos : 0 < p i := lt_of_le_of_ne (hp_nonneg i) (Ne.symm hpi)
          conv_lhs => arg 1; rw [← Real.rpow_one (p i)]
          rw [← Real.rpow_add hpos]; ring_nf
    have hrhs : ∑ i : m, p i * ((p i) ^ (α - 1)) ^ q = ∑ i : m, (p i) ^ β :=
      Finset.sum_congr rfl fun i _ => by
        by_cases hpi : p i = 0
        · simp [hpi, Real.zero_rpow hβ.ne']
        · have hpos : 0 < p i := lt_of_le_of_ne (hp_nonneg i) (Ne.symm hpi)
          rw [← Real.rpow_mul hpos.le]
          conv_lhs => arg 1; rw [← Real.rpow_one (p i)]
          rw [← Real.rpow_add hpos]
          congr 1
          have h1a : (α - 1) ≠ 0 := (sub_pos.mpr hα_gt).ne'
          simp only [q]; field_simp [h1a]
    simp only [smul_eq_mul] at hj
    rw [hlhs, hrhs] at hj
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hZa q) hj
    rw [Real.log_rpow hZa] at hlog
    have h1a : 0 < α - 1 := sub_pos.mpr hα_gt
    have h1b : 0 < β - 1 := sub_pos.mpr hβ_gt
    have hmul := mul_le_mul_of_nonneg_right hlog h1a.le
    have hqeq : q * Real.log (∑ i : m, (p i) ^ α) * (α - 1) =
        (β - 1) * Real.log (∑ i : m, (p i) ^ α) := by
      simp only [q]; field_simp [h1a.ne']
    have hrew_a : Real.log (∑ i : m, (p i) ^ α) / (1 - α) =
        -Real.log (∑ i : m, (p i) ^ α) / (α - 1) := by
      have : 1 - α = -(α - 1) := by ring
      rw [this, div_neg, neg_div]
    have hrew_b : Real.log (∑ i : m, (p i) ^ β) / (1 - β) =
        -Real.log (∑ i : m, (p i) ^ β) / (β - 1) := by
      have : 1 - β = -(β - 1) := by ring
      rw [this, div_neg, neg_div]
    rw [hrew_a, hrew_b, div_le_div_iff₀ h1b h1a]
    linarith

lemma minEntropy_le_log_support_card [Nonempty m] {p : m → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : m, p i = 1)
    {S : Finset m} (hsupp : ∀ i, i ∉ S → p i = 0) :
    minEntropy p ≤ Real.log (S.card : ℝ) :=
  (minEntropy_le_renyiEntropy zero_lt_one hp_nonneg hp_sum).trans
    (renyiEntropy_le_log_support_card zero_lt_one hp_nonneg hp_sum hsupp)

/-- Purified Gibbs-state Rényi entropy `S_α(Ψ_β; L L̄)` for `α ∈ (0, ∞)`. -/
noncomputable def purifiedRenyi {IL IR : Type*} [Fintype IL] [DecidableEq IL]
    [Fintype IR] [DecidableEq IR]
    (H : Matrix (IL × IR) (IL × IR) ℂ) (β α : ℝ) : ℝ :=
  renyiEntropy α (purifiedMarginalLL_isHermitian H β).eigenvalues

/-- Purified Gibbs-state min-entropy `S_∞(Ψ_β; L L̄)`. -/
noncomputable def purifiedMinEntropy {IL IR : Type*} [Fintype IL] [DecidableEq IL] [Nonempty IL]
    [Fintype IR] [DecidableEq IR]
    (H : Matrix (IL × IR) (IL × IR) ℂ) (β : ℝ) : ℝ :=
  minEntropy (purifiedMarginalLL_isHermitian H β).eigenvalues

lemma purifiedMarginalLL_eigs_nonneg {IL IR : Type*} [Fintype IL] [DecidableEq IL] [Nonempty IL]
    [Fintype IR] [DecidableEq IR] [Nonempty IR]
    {H : Matrix (IL × IR) (IL × IR) ℂ} (hH : H.IsHermitian) (β : ℝ) (i : IL × IL) :
    0 ≤ (purifiedMarginalLL_isHermitian H β).eigenvalues i :=
  (purifiedMarginalLL_posSemidef hH β).eigenvalues_nonneg i

lemma purifiedMarginalLL_eigs_sum {IL IR : Type*} [Fintype IL] [DecidableEq IL] [Nonempty IL]
    [Fintype IR] [DecidableEq IR] [Nonempty IR]
    {H : Matrix (IL × IR) (IL × IR) ℂ} (hH : H.IsHermitian) (β : ℝ) :
    ∑ i : IL × IL, (purifiedMarginalLL_isHermitian H β).eigenvalues i = 1 := by
  rw [eigenvalues_sum_eq_trace_re, purifiedMarginalLL_trace hH β, Complex.one_re]

lemma purifiedRenyi_le_half {IL IR : Type*} [Fintype IL] [DecidableEq IL] [Nonempty IL]
    [Fintype IR] [DecidableEq IR] [Nonempty IR]
    {H : Matrix (IL × IR) (IL × IR) ℂ} (hH : H.IsHermitian) (β : ℝ) {α : ℝ} (hα : 1 / 2 ≤ α) :
    purifiedRenyi H β α ≤ purifiedRenyi H β (1 / 2) :=
  renyiEntropy_antitone (by norm_num) hα
    (purifiedMarginalLL_eigs_nonneg hH β) (purifiedMarginalLL_eigs_sum hH β)

lemma purifiedMinEntropy_le_renyi {IL IR : Type*} [Fintype IL] [DecidableEq IL] [Nonempty IL]
    [Fintype IR] [DecidableEq IR] [Nonempty IR]
    {H : Matrix (IL × IR) (IL × IR) ℂ} (hH : H.IsHermitian) (β : ℝ) {α : ℝ} (hα : 0 < α) :
    purifiedMinEntropy H β ≤ purifiedRenyi H β α :=
  minEntropy_le_renyiEntropy hα
    (purifiedMarginalLL_eigs_nonneg hH β) (purifiedMarginalLL_eigs_sum hH β)

lemma purifiedRenyi_le_minEntropy_scaled {IL IR : Type*} [Fintype IL] [DecidableEq IL] [Nonempty IL]
    [Fintype IR] [DecidableEq IR] [Nonempty IR]
    {H : Matrix (IL × IR) (IL × IR) ℂ} (hH : H.IsHermitian) (β : ℝ) {α : ℝ} (hα : 1 < α) :
    purifiedRenyi H β α ≤ (α / (α - 1)) * purifiedMinEntropy H β :=
  renyiEntropy_le_minEntropy_scaled hα
    (purifiedMarginalLL_eigs_nonneg hH β) (purifiedMarginalLL_eigs_sum hH β)

/-- Quantum relative entropy `D(τ ‖ ω) = Re Tr(τ (log τ - log ω))` for positive-definite `τ, ω`. -/
noncomputable def quantumRelEntropy [DecidableEq m]
    {τ ω : Matrix m m ℂ} (hτ : τ.IsHermitian) (hω : ω.IsHermitian) : ℝ :=
  (τ * (hermFunc hτ Real.log - hermFunc hω Real.log)).trace.re

/-- Shared eigenbasis expansion helper for two positive-definite density operators `τ, ω`. -/
lemma relEntropy_eigenbasis_expand [DecidableEq m]
    {τ ω : Matrix m m ℂ} (hτ : τ.IsHermitian) (hω : ω.IsHermitian) :
    ∃ W : Matrix m m ℂ,
      (∀ i : m, ∑ j : m, Complex.normSq (W i j) = 1) ∧
      (∀ j : m, ∑ i : m, Complex.normSq (W i j) = 1) ∧
      quantumRelEntropy hτ hω =
        ∑ i : m, ∑ j : m, Complex.normSq (W i j) *
          (hτ.eigenvalues i * (Real.log (hτ.eigenvalues i) - Real.log (hω.eigenvalues j))) := by
  let U := hτ.eigenvectorUnitary
  let V := hω.eigenvectorUnitary
  let W : Matrix m m ℂ := (U : Matrix m m ℂ)ᴴ * (V : Matrix m m ℂ)
  have hWWs : W * Wᴴ = 1 := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Matrix m m ℂ), unitary_mul_conjTranspose V, Matrix.one_mul,
      unitary_conjTranspose_mul U]
  have hWsW : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix m m ℂ), unitary_mul_conjTranspose U, Matrix.one_mul,
      unitary_conjTranspose_mul V]
  have hrow : ∀ i : m, ∑ j : m, Complex.normSq (W i j) = 1 := by
    intro i
    have h1 := congrArg (fun M : Matrix m m ℂ => (M i i).re) hWWs
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.re_sum, Complex.one_re] at h1
    exact (Finset.sum_congr rfl fun j _ => (complex_mul_star_self_re (W i j)).symm).trans h1
  have hcol : ∀ j : m, ∑ i : m, Complex.normSq (W i j) = 1 := by
    intro j
    have h1 := congrArg (fun M : Matrix m m ℂ => (M j j).re) hWsW
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.re_sum, Complex.one_re] at h1
    exact (Finset.sum_congr rfl fun i _ => (complex_star_mul_self_re (W i j)).symm).trans h1
  refine ⟨W, hrow, hcol, ?_⟩
  unfold quantumRelEntropy
  have ht1 : (τ * hermFunc hτ Real.log).trace.re =
      ∑ i : m, hτ.eigenvalues i * Real.log (hτ.eigenvalues i) := by
    have hτ_eq : τ = (U : Matrix m m ℂ) * Matrix.diagonal (fun i => (hτ.eigenvalues i : ℂ)) *
        (U : Matrix m m ℂ)ᴴ := hermitian_spectral_eq hτ
    change (τ * ((U : Matrix m m ℂ) * Matrix.diagonal (fun i => (Real.log (hτ.eigenvalues i) : ℂ)) *
        (U : Matrix m m ℂ)ᴴ)).trace.re = _
    conv_lhs => arg 1; arg 1; arg 1; rw [hτ_eq]
    have : ((U : Matrix m m ℂ) * Matrix.diagonal (fun i => (hτ.eigenvalues i : ℂ)) *
        (U : Matrix m m ℂ)ᴴ * ((U : Matrix m m ℂ) *
        Matrix.diagonal (fun i => (Real.log (hτ.eigenvalues i) : ℂ)) *
        (U : Matrix m m ℂ)ᴴ)).trace =
        (Matrix.diagonal (fun i => (hτ.eigenvalues i : ℂ)) *
        Matrix.diagonal (fun i => (Real.log (hτ.eigenvalues i) : ℂ))).trace := by
      rw [Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Matrix m m ℂ)ᴴ, unitary_conjTranspose_mul U, Matrix.one_mul,
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc, unitary_conjTranspose_mul U, Matrix.mul_one]
      rw [Matrix.trace_mul_comm]
    rw [this]
    simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul_diagonal]
  have ht2 : (τ * hermFunc hω Real.log).trace.re =
      ∑ i : m, ∑ j : m, Complex.normSq (W i j) *
        (hτ.eigenvalues i * Real.log (hω.eigenvalues j)) := by
    have hτ_eq : τ = (U : Matrix m m ℂ) * Matrix.diagonal (fun i => (hτ.eigenvalues i : ℂ)) *
        (U : Matrix m m ℂ)ᴴ := hermitian_spectral_eq hτ
    have hω_log : hermFunc hω Real.log =
        (V : Matrix m m ℂ) * Matrix.diagonal (fun j => (Real.log (hω.eigenvalues j) : ℂ)) *
        (V : Matrix m m ℂ)ᴴ := rfl
    rw [hω_log]
    conv_lhs => arg 1; arg 1; arg 1; rw [hτ_eq]
    have : ((U : Matrix m m ℂ) * Matrix.diagonal (fun i => (hτ.eigenvalues i : ℂ)) *
        (U : Matrix m m ℂ)ᴴ * ((V : Matrix m m ℂ) *
        Matrix.diagonal (fun j => (Real.log (hω.eigenvalues j) : ℂ)) *
        (V : Matrix m m ℂ)ᴴ)).trace =
        (Matrix.diagonal (fun i => (hτ.eigenvalues i : ℂ)) * (W *
        Matrix.diagonal (fun j => (Real.log (hω.eigenvalues j) : ℂ)) * Wᴴ)).trace := by
      have h1 := Matrix.trace_mul_comm (U : Matrix m m ℂ)
        (Matrix.diagonal (fun i => (hτ.eigenvalues i : ℂ)) * (U : Matrix m m ℂ)ᴴ *
         ((V : Matrix m m ℂ) * Matrix.diagonal (fun j => (Real.log (hω.eigenvalues j) : ℂ)) *
          (V : Matrix m m ℂ)ᴴ))
      simp only [Matrix.mul_assoc] at h1 ⊢
      rw [h1]
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [this]
    have hdiag_entry : ∀ i : m,
        ((Matrix.diagonal (fun i => (hτ.eigenvalues i : ℂ)) *
          (W * Matrix.diagonal (fun j => (Real.log (hω.eigenvalues j) : ℂ)) * Wᴴ)) i i).re =
        ∑ j : m, Complex.normSq (W i j) * (hτ.eigenvalues i * Real.log (hω.eigenvalues j)) := by
      intro i
      rw [Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      have hw : W i j * star (W i j) = (Complex.normSq (W i j) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      have heq : (hτ.eigenvalues i : ℂ) * (W i j * (Real.log (hω.eigenvalues j) : ℂ) *
          star (W i j)) = ((Complex.normSq (W i j) *
          (hτ.eigenvalues i * Real.log (hω.eigenvalues j)) : ℝ) : ℂ) := by
        calc (hτ.eigenvalues i : ℂ) * (W i j * (Real.log (hω.eigenvalues j) : ℂ) * star (W i j))
            = (W i j * star (W i j)) * ((hτ.eigenvalues i : ℂ) * (Real.log (hω.eigenvalues j) : ℂ)) := by ring
          _ = (Complex.normSq (W i j) : ℂ) * ((hτ.eigenvalues i : ℂ) * (Real.log (hω.eigenvalues j) : ℂ)) := by rw [hw]
          _ = _ := by push_cast; ring
      rw [heq, Complex.ofReal_re]
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => hdiag_entry i
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, ht1, ht2]
  calc ∑ i : m, hτ.eigenvalues i * Real.log (hτ.eigenvalues i) -
        ∑ i : m, ∑ j : m, Complex.normSq (W i j) * (hτ.eigenvalues i * Real.log (hω.eigenvalues j))
      = ∑ i : m, (∑ j : m, Complex.normSq (W i j)) * (hτ.eigenvalues i * Real.log (hτ.eigenvalues i)) -
        ∑ i : m, ∑ j : m, Complex.normSq (W i j) * (hτ.eigenvalues i * Real.log (hω.eigenvalues j)) := by
          simp_rw [hrow, one_mul]
    _ = ∑ i : m, ∑ j : m, Complex.normSq (W i j) *
          (hτ.eigenvalues i * (Real.log (hτ.eigenvalues i) - Real.log (hω.eigenvalues j))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring

/-- Klein's inequality: for positive-definite density operators `τ, ω`, `D(τ ‖ ω) ≥ 0`. -/
lemma quantumRelEntropy_nonneg [DecidableEq m]
    {τ ω : Matrix m m ℂ} (hτ : τ.PosDef) (hω : ω.PosDef)
    (hτ_tr : τ.trace = 1) (hω_tr : ω.trace = 1) :
    0 ≤ quantumRelEntropy hτ.1 hω.1 := by
  obtain ⟨W, hrow, hcol, hexpand⟩ := relEntropy_eigenbasis_expand hτ.1 hω.1
  have hlam_pos : ∀ i, 0 < hτ.1.eigenvalues i := fun i => hτ.eigenvalues_pos i
  have hnu_pos : ∀ j, 0 < hω.1.eigenvalues j := fun j => hω.eigenvalues_pos j
  have hτ_sum : ∑ i : m, hτ.1.eigenvalues i = 1 := by
    rw [eigenvalues_sum_eq_trace_re, hτ_tr, Complex.one_re]
  have hω_sum : ∑ j : m, hω.1.eigenvalues j = 1 := by
    rw [eigenvalues_sum_eq_trace_re, hω_tr, Complex.one_re]
  rw [hexpand]
  calc (0 : ℝ)
      = ∑ i : m, ∑ j : m, Complex.normSq (W i j) * (hτ.1.eigenvalues i - hω.1.eigenvalues j) := by
          have h1 : ∑ i : m, ∑ j : m, Complex.normSq (W i j) * hτ.1.eigenvalues i = 1 := by
            simp_rw [← Finset.sum_mul, hrow, one_mul, hτ_sum]
          have h2 : ∑ i : m, ∑ j : m, Complex.normSq (W i j) * hω.1.eigenvalues j = 1 := by
            rw [Finset.sum_comm]
            simp_rw [← Finset.sum_mul, hcol, one_mul, hω_sum]
          simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
    _ ≤ ∑ i : m, ∑ j : m, Complex.normSq (W i j) *
          (hτ.1.eigenvalues i * (Real.log (hτ.1.eigenvalues i) - Real.log (hω.1.eigenvalues j))) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
          have hlog := Real.log_le_sub_one_of_pos (div_pos (hnu_pos j) (hlam_pos i))
          rw [Real.log_div (hnu_pos j).ne' (hlam_pos i).ne'] at hlog
          have hm := mul_le_mul_of_nonneg_left hlog (hlam_pos i).le
          have hs : hτ.1.eigenvalues i * (hω.1.eigenvalues j / hτ.1.eigenvalues i - 1) =
              hω.1.eigenvalues j - hτ.1.eigenvalues i := by
            field_simp [(hlam_pos i).ne']
          linarith

end Entropy

end PurifiedGibbs
