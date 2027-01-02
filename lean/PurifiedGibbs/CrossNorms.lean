import PurifiedGibbs.Basic

/-!
# PurifiedGibbs.CrossNorms

Formalizes:
- **Definition 2** (`def:isit_cross_norms`): Projective cross norms `projCrossNorm2` (`‖·‖_{π,2}`)
  and `projCrossNormInf` (`‖·‖_{π,∞}`).
- Singular values and operator-Schmidt decomposition of finite bipartite operators.
- **Lemma 2** (`lem:isit_norms`):
  - `(i)` `projCrossNorm2 M = ∑ j, singularValues (bipartiteRearrange M) j`
  - `(ii)` `opNorm M ≤ projCrossNormInf M`, subadditivity of `‖·‖_{π,2}` and `‖·‖_{π,∞}`
  - `(iii)` Spectrum of `purifiedMarginalLL H β` matches `s_j² / Z_β(H)`
- **Lemma 1** (`lem:isit_schmidt_entropy`):
  `S_{1/2}(Ψ_β; L L̄) = 2 * log (‖A_β‖_{π,2} / √Z_β(H))`.
-/

open scoped BigOperators Matrix Kronecker ComplexOrder
open Matrix
set_option linter.unusedSectionVars false

namespace PurifiedGibbs

section CrossNormDefs

variable {IL IR : Type*} [Fintype IL] [DecidableEq IL] [Fintype IR] [DecidableEq IR]

/-- Matrix unit `E_{i,j}` with entry `1` at `(i, j)` and `0` elsewhere. -/
def unitMatrix {ι : Type*} [DecidableEq ι] (i j : ι) : Matrix ι ι ℂ :=
  fun r s => if r = i ∧ s = j then 1 else 0

@[simp] lemma unitMatrix_apply {ι : Type*} [DecidableEq ι] (i j r s : ι) :
    unitMatrix i j r s = if r = i ∧ s = j then 1 else 0 := rfl

lemma hsNorm_unitMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    hsNorm (unitMatrix i j : Matrix ι ι ℂ) = 1 := by
  have hsq : hsNorm (unitMatrix i j : Matrix ι ι ℂ) ^ 2 = 1 := by
    rw [hsNorm_sq, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [unitMatrix]
      · intro s _ hs; simp [unitMatrix, hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr; simp [unitMatrix, hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  nlinarith [hsNorm_nonneg (unitMatrix i j : Matrix ι ι ℂ)]

lemma opNorm_unitMatrix_le {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    opNorm (unitMatrix i j : Matrix ι ι ℂ) ≤ 1 := by
  refine opNorm_le_of_mulVec _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖Matrix.toEuclideanLin (unitMatrix i j : Matrix ι ι ℂ) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [euclidean_norm_sq, euclidean_norm_sq, Finset.sum_eq_single i]
    · have hval : Matrix.toEuclideanLin (unitMatrix i j : Matrix ι ι ℂ) x i = x j := by
        simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, unitMatrix]
      rw [hval]
      exact Finset.single_le_sum (fun r _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    · intro r _ hr
      have hval : Matrix.toEuclideanLin (unitMatrix i j : Matrix ι ι ℂ) x r = 0 := by
        simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, unitMatrix, hr]
      simp [hval]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (unitMatrix i j : Matrix ι ι ℂ) x), norm_nonneg x]

/-- Characteristic polynomial of a diagonal matrix. -/
lemma charpoly_diagonal_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    (Matrix.diagonal d).charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (d i)) := by
  have hcd : charmatrix (Matrix.diagonal d) =
      Matrix.diagonal (fun i : ι => Polynomial.X - Polynomial.C (d i)) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [charmatrix, Matrix.diagonal_apply_eq]
    · simp [charmatrix, Matrix.diagonal_apply_ne _ hij]
  show (charmatrix (Matrix.diagonal d)).det = _
  rw [hcd, Matrix.det_diagonal]

/-- Characteristic polynomial of a unitary conjugate of a diagonal matrix. -/
lemma unitary_conj_diagonal_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (d : ι → ℂ) :
    ((U : Matrix ι ι ℂ) * Matrix.diagonal d * (U : Matrix ι ι ℂ)ᴴ).charpoly =
      ∏ i : ι, (Polynomial.X - Polynomial.C (d i)) := by
  let Uc : Matrix ι ι (Polynomial ℂ) := (U : Matrix ι ι ℂ).map Polynomial.C
  let Vc : Matrix ι ι (Polynomial ℂ) := ((U : Matrix ι ι ℂ)ᴴ).map Polynomial.C
  have hUV : Uc * Vc = 1 := by
    change (U : Matrix ι ι ℂ).map Polynomial.C * ((U : Matrix ι ι ℂ)ᴴ).map Polynomial.C = 1
    rw [← Matrix.map_mul (f := Polynomial.C), unitary_mul_conjTranspose U,
      Matrix.map_one _ (map_zero Polynomial.C) (map_one Polynomial.C)]
  have hcm : charmatrix ((U : Matrix ι ι ℂ) * Matrix.diagonal d * (U : Matrix ι ι ℂ)ᴴ) =
      Uc * charmatrix (Matrix.diagonal d) * Vc := by
    rw [charmatrix, charmatrix]
    change Matrix.scalar ι Polynomial.X -
        ((U : Matrix ι ι ℂ) * Matrix.diagonal d * (U : Matrix ι ι ℂ)ᴴ).map Polynomial.C =
      Uc * (Matrix.scalar ι Polynomial.X - (Matrix.diagonal d).map Polynomial.C) * Vc
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have h1 : Uc * Matrix.scalar ι Polynomial.X * Vc = Matrix.scalar ι Polynomial.X := by
      have hd : Matrix.scalar ι Polynomial.X = (Polynomial.X : Polynomial ℂ) • (1 : Matrix ι ι (Polynomial ℂ)) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
        · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUV]
    have h2 : Uc * (Matrix.diagonal d).map Polynomial.C * Vc =
        ((U : Matrix ι ι ℂ) * Matrix.diagonal d * (U : Matrix ι ι ℂ)ᴴ).map Polynomial.C := by
      simp only [Uc, Vc, ← Matrix.map_mul]
    rw [h1, h2]
  have hdiag : (charmatrix (Matrix.diagonal d)).det = ∏ i : ι, (Polynomial.X - Polynomial.C (d i)) := by
    have hcd : charmatrix (Matrix.diagonal d) =
        Matrix.diagonal (fun i : ι => Polynomial.X - Polynomial.C (d i)) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [charmatrix, Matrix.diagonal_apply_eq]
      · simp [charmatrix, Matrix.diagonal_apply_ne _ hij]
    rw [hcd, Matrix.det_diagonal]
  calc ((U : Matrix ι ι ℂ) * Matrix.diagonal d * (U : Matrix ι ι ℂ)ᴴ).charpoly
      = (charmatrix ((U : Matrix ι ι ℂ) * Matrix.diagonal d * (U : Matrix ι ι ℂ)ᴴ)).det := rfl
    _ = (Uc * charmatrix (Matrix.diagonal d) * Vc).det := by rw [hcm]
    _ = Uc.det * (charmatrix (Matrix.diagonal d)).det * Vc.det := by
          rw [Matrix.det_mul, Matrix.det_mul]
    _ = (charmatrix (Matrix.diagonal d)).det * (Uc * Vc).det := by
          rw [Matrix.det_mul]; ring
    _ = (charmatrix (Matrix.diagonal d)).det := by rw [hUV, Matrix.det_one, mul_one]
    _ = ∏ i : ι, (Polynomial.X - Polynomial.C (d i)) := hdiag

/-- Characteristic polynomial of a Hermitian complex matrix factors over its eigenvalues. -/
lemma hermitian_charpoly_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    M.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (hM.eigenvalues i : ℂ)) := by
  conv_lhs => rw [hermitian_spectral_eq hM]
  exact unitary_conj_diagonal_charpoly hM.eigenvectorUnitary _

/-- A finite tensor decomposition `M = ∑ u : Fin q, A u ⊗ₖ B u` across `H_L ⊗ H_R`. -/
structure TensorDecomp (M : Matrix (IL × IR) (IL × IR) ℂ) where
  q : ℕ
  A : Fin q → Matrix IL IL ℂ
  B : Fin q → Matrix IR IR ℂ
  eq_sum : M = ∑ u : Fin q, A u ⊗ₖ B u

lemma TensorDecomp.cost2_nonneg {M : Matrix (IL × IR) (IL × IR) ℂ} (D : TensorDecomp M) :
    0 ≤ ∑ u : Fin D.q, hsNorm (D.A u) * hsNorm (D.B u) :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _)

lemma TensorDecomp.costInf_nonneg {M : Matrix (IL × IR) (IL × IR) ℂ} (D : TensorDecomp M) :
    0 ≤ ∑ u : Fin D.q, opNorm (D.A u) * opNorm (D.B u) :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _)

/-- Every bipartite matrix admits a finite tensor decomposition (matrix-unit expansion on `L`). -/
noncomputable def TensorDecomp.ofLeftBasis (M : Matrix (IL × IR) (IL × IR) ℂ) : TensorDecomp M where
  q := Fintype.card (IL × IL)
  A u := unitMatrix ((Fintype.equivFin (IL × IL)).symm u).1 ((Fintype.equivFin (IL × IL)).symm u).2
  B u iR jR := M (((Fintype.equivFin (IL × IL)).symm u).1, iR) (((Fintype.equivFin (IL × IL)).symm u).2, jR)
  eq_sum := by
    let e : Fin (Fintype.card (IL × IL)) ≃ IL × IL := (Fintype.equivFin (IL × IL)).symm
    ext ⟨iL, iR⟩ ⟨jL, jR⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    rw [Finset.sum_eq_single (e.symm (iL, jL))]
    · simp [e, unitMatrix]
    · intro u _ hu
      have hne : e u ≠ (iL, jL) := fun h => hu (by rw [← h, Equiv.symm_apply_apply])
      have hpair : ¬(iL = (e u).1 ∧ jL = (e u).2) := fun h => hne (Prod.ext h.1.symm h.2.symm)
      simp [e, unitMatrix, hpair]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Definition 2 (`def:isit_cross_norms`): Projective cross norm `‖M‖_{π,2}`. -/
noncomputable def projCrossNorm2 (M : Matrix (IL × IR) (IL × IR) ℂ) : ℝ :=
  sInf {c : ℝ | ∃ D : TensorDecomp M, c = ∑ u : Fin D.q, hsNorm (D.A u) * hsNorm (D.B u)}

/-- Definition 2 (`def:isit_cross_norms`): Projective cross norm `‖M‖_{π,∞}`. -/
noncomputable def projCrossNormInf (M : Matrix (IL × IR) (IL × IR) ℂ) : ℝ :=
  sInf {c : ℝ | ∃ D : TensorDecomp M, c = ∑ u : Fin D.q, opNorm (D.A u) * opNorm (D.B u)}

lemma projCrossNorm2_bddBelow (M : Matrix (IL × IR) (IL × IR) ℂ) :
    BddBelow {c : ℝ | ∃ D : TensorDecomp M, c = ∑ u : Fin D.q, hsNorm (D.A u) * hsNorm (D.B u)} :=
  ⟨0, by rintro _ ⟨D, rfl⟩; exact D.cost2_nonneg⟩

lemma projCrossNormInf_bddBelow (M : Matrix (IL × IR) (IL × IR) ℂ) :
    BddBelow {c : ℝ | ∃ D : TensorDecomp M, c = ∑ u : Fin D.q, opNorm (D.A u) * opNorm (D.B u)} :=
  ⟨0, by rintro _ ⟨D, rfl⟩; exact D.costInf_nonneg⟩

lemma projCrossNorm2_nonempty (M : Matrix (IL × IR) (IL × IR) ℂ) :
    {c : ℝ | ∃ D : TensorDecomp M, c = ∑ u : Fin D.q, hsNorm (D.A u) * hsNorm (D.B u)}.Nonempty :=
  ⟨_, TensorDecomp.ofLeftBasis M, rfl⟩

lemma projCrossNormInf_nonempty (M : Matrix (IL × IR) (IL × IR) ℂ) :
    {c : ℝ | ∃ D : TensorDecomp M, c = ∑ u : Fin D.q, opNorm (D.A u) * opNorm (D.B u)}.Nonempty :=
  ⟨_, TensorDecomp.ofLeftBasis M, rfl⟩

lemma projCrossNorm2_nonneg (M : Matrix (IL × IR) (IL × IR) ℂ) : 0 ≤ projCrossNorm2 M :=
  Real.sInf_nonneg (by rintro _ ⟨D, rfl⟩; exact D.cost2_nonneg)

lemma projCrossNormInf_nonneg (M : Matrix (IL × IR) (IL × IR) ℂ) : 0 ≤ projCrossNormInf M :=
  Real.sInf_nonneg (by rintro _ ⟨D, rfl⟩; exact D.costInf_nonneg)

lemma projCrossNorm2_le_decomp {M : Matrix (IL × IR) (IL × IR) ℂ} (D : TensorDecomp M) :
    projCrossNorm2 M ≤ ∑ u : Fin D.q, hsNorm (D.A u) * hsNorm (D.B u) :=
  csInf_le (projCrossNorm2_bddBelow M) ⟨D, rfl⟩

lemma projCrossNormInf_le_decomp {M : Matrix (IL × IR) (IL × IR) ℂ} (D : TensorDecomp M) :
    projCrossNormInf M ≤ ∑ u : Fin D.q, opNorm (D.A u) * opNorm (D.B u) :=
  csInf_le (projCrossNormInf_bddBelow M) ⟨D, rfl⟩

lemma le_projCrossNorm2_of_forall {M : Matrix (IL × IR) (IL × IR) ℂ} {c : ℝ}
    (h : ∀ D : TensorDecomp M, c ≤ ∑ u : Fin D.q, hsNorm (D.A u) * hsNorm (D.B u)) :
    c ≤ projCrossNorm2 M :=
  le_csInf (projCrossNorm2_nonempty M) (by rintro _ ⟨D, rfl⟩; exact h D)

lemma le_projCrossNormInf_of_forall {M : Matrix (IL × IR) (IL × IR) ℂ} {c : ℝ}
    (h : ∀ D : TensorDecomp M, c ≤ ∑ u : Fin D.q, opNorm (D.A u) * opNorm (D.B u)) :
    c ≤ projCrossNormInf M :=
  le_csInf (projCrossNormInf_nonempty M) (by rintro _ ⟨D, rfl⟩; exact h D)

lemma projCrossNorm2_kronecker_le (A : Matrix IL IL ℂ) (B : Matrix IR IR ℂ) :
    projCrossNorm2 (A ⊗ₖ B) ≤ hsNorm A * hsNorm B := by
  let D : TensorDecomp (A ⊗ₖ B) := ⟨1, fun _ => A, fun _ => B, by simp⟩
  simpa [D] using projCrossNorm2_le_decomp D

lemma projCrossNormInf_kronecker_le (A : Matrix IL IL ℂ) (B : Matrix IR IR ℂ) :
    projCrossNormInf (A ⊗ₖ B) ≤ opNorm A * opNorm B := by
  let D : TensorDecomp (A ⊗ₖ B) := ⟨1, fun _ => A, fun _ => B, by simp⟩
  simpa [D] using projCrossNormInf_le_decomp D

@[simp] lemma projCrossNorm2_zero : projCrossNorm2 (0 : Matrix (IL × IR) (IL × IR) ℂ) = 0 := by
  apply le_antisymm _ (projCrossNorm2_nonneg 0)
  have h := projCrossNorm2_kronecker_le (0 : Matrix IL IL ℂ) (0 : Matrix IR IR ℂ)
  have hz : (0 : Matrix IL IL ℂ) ⊗ₖ (0 : Matrix IR IR ℂ) = 0 := by ext ⟨i, a⟩ ⟨j, b⟩; simp
  simpa [hz] using h

@[simp] lemma projCrossNormInf_zero : projCrossNormInf (0 : Matrix (IL × IR) (IL × IR) ℂ) = 0 := by
  apply le_antisymm _ (projCrossNormInf_nonneg 0)
  have h := projCrossNormInf_kronecker_le (0 : Matrix IL IL ℂ) (0 : Matrix IR IR ℂ)
  have hz : (0 : Matrix IL IL ℂ) ⊗ₖ (0 : Matrix IR IR ℂ) = 0 := by ext ⟨i, a⟩ ⟨j, b⟩; simp
  simpa [hz] using h

/-- Concatenate two finite tensor decompositions for `M + N`. -/
def TensorDecomp.add {M N : Matrix (IL × IR) (IL × IR) ℂ}
    (DM : TensorDecomp M) (DN : TensorDecomp N) : TensorDecomp (M + N) where
  q := DM.q + DN.q
  A := Fin.append DM.A DN.A
  B := Fin.append DM.B DN.B
  eq_sum := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← DM.eq_sum, ← DN.eq_sum]

/-- Scale a tensor decomposition by `c : ℂ`. -/
def TensorDecomp.smul {M : Matrix (IL × IR) (IL × IR) ℂ} (c : ℂ)
    (D : TensorDecomp M) : TensorDecomp (c • M) where
  q := D.q
  A := fun u => c • D.A u
  B := D.B
  eq_sum := by
    conv_lhs => rw [D.eq_sum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [Matrix.kroneckerMap_apply, mul_assoc]

/-- Lemma 2(ii), operator-norm domination: `‖M‖_∞ ≤ ‖M‖_{π,∞}`. -/
theorem opNorm_le_projCrossNormInf (M : Matrix (IL × IR) (IL × IR) ℂ) :
    opNorm M ≤ projCrossNormInf M := by
  refine le_projCrossNormInf_of_forall fun D => ?_
  conv_lhs => rw [D.eq_sum]
  have hsum : ∀ (s : Finset (Fin D.q)),
      opNorm (∑ u ∈ s, D.A u ⊗ₖ D.B u) ≤ ∑ u ∈ s, opNorm (D.A u) * opNorm (D.B u) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact (opNorm_add_le _ _).trans (add_le_add (opNorm_kronecker_le _ _) ih)
  exact hsum Finset.univ

/-- Lemma 2(ii), subadditivity of `‖·‖_{π,2}`. -/
theorem projCrossNorm2_add_le (M N : Matrix (IL × IR) (IL × IR) ℂ) :
    projCrossNorm2 (M + N) ≤ projCrossNorm2 M + projCrossNorm2 N := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨cM, ⟨DM, rfl⟩, hcM⟩ := exists_lt_of_csInf_lt (projCrossNorm2_nonempty M)
    (show projCrossNorm2 M < projCrossNorm2 M + ε / 2 by linarith)
  obtain ⟨cN, ⟨DN, rfl⟩, hcN⟩ := exists_lt_of_csInf_lt (projCrossNorm2_nonempty N)
    (show projCrossNorm2 N < projCrossNorm2 N + ε / 2 by linarith)
  have hle := projCrossNorm2_le_decomp (DM.add DN)
  have hcost : ∑ u : Fin (DM.add DN).q, hsNorm ((DM.add DN).A u) * hsNorm ((DM.add DN).B u) =
      (∑ u : Fin DM.q, hsNorm (DM.A u) * hsNorm (DM.B u)) +
      (∑ u : Fin DN.q, hsNorm (DN.A u) * hsNorm (DN.B u)) := by
    change ∑ u : Fin (DM.q + DN.q), _ = _
    rw [Fin.sum_univ_add]
    simp [TensorDecomp.add]
  linarith

/-- Lemma 2(ii), subadditivity of `‖·‖_{π,∞}`. -/
theorem projCrossNormInf_add_le (M N : Matrix (IL × IR) (IL × IR) ℂ) :
    projCrossNormInf (M + N) ≤ projCrossNormInf M + projCrossNormInf N := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨cM, ⟨DM, rfl⟩, hcM⟩ := exists_lt_of_csInf_lt (projCrossNormInf_nonempty M)
    (show projCrossNormInf M < projCrossNormInf M + ε / 2 by linarith)
  obtain ⟨cN, ⟨DN, rfl⟩, hcN⟩ := exists_lt_of_csInf_lt (projCrossNormInf_nonempty N)
    (show projCrossNormInf N < projCrossNormInf N + ε / 2 by linarith)
  have hle := projCrossNormInf_le_decomp (DM.add DN)
  have hcost : ∑ u : Fin (DM.add DN).q, opNorm ((DM.add DN).A u) * opNorm ((DM.add DN).B u) =
      (∑ u : Fin DM.q, opNorm (DM.A u) * opNorm (DM.B u)) +
      (∑ u : Fin DN.q, opNorm (DN.A u) * opNorm (DN.B u)) := by
    change ∑ u : Fin (DM.q + DN.q), _ = _
    rw [Fin.sum_univ_add]
    simp [TensorDecomp.add]
  linarith

lemma projCrossNorm2_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (IL × IR) (IL × IR) ℂ) :
    projCrossNorm2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, projCrossNorm2 (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (projCrossNorm2_add_le _ _).trans (add_le_add_left ih _)

lemma projCrossNormInf_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (IL × IR) (IL × IR) ℂ) :
    projCrossNormInf (∑ i ∈ s, f i) ≤ ∑ i ∈ s, projCrossNormInf (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (projCrossNormInf_add_le _ _).trans (add_le_add_left ih _)

lemma projCrossNorm2_smul_le (c : ℂ) (M : Matrix (IL × IR) (IL × IR) ℂ) :
    projCrossNorm2 (c • M) ≤ ‖c‖ * projCrossNorm2 M := by
  by_cases hc : ‖c‖ = 0
  · have hc0 : c = 0 := norm_eq_zero.mp hc
    subst hc0; simp
  · have hcpos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨d, ⟨D, rfl⟩, hd⟩ := exists_lt_of_csInf_lt (projCrossNorm2_nonempty M)
      (show projCrossNorm2 M < projCrossNorm2 M + ε / ‖c‖ by linarith [div_pos hε hcpos])
    have hle := projCrossNorm2_le_decomp (D.smul c)
    have hcost : ∑ u : Fin (D.smul c).q, hsNorm ((D.smul c).A u) * hsNorm ((D.smul c).B u) =
        ‖c‖ * ∑ u : Fin D.q, hsNorm (D.A u) * hsNorm (D.B u) := by
      simp only [TensorDecomp.smul, hsNorm_smul, Finset.mul_sum, mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left hd.le hcpos.le
    rw [mul_add, mul_div_cancel₀ _ hcpos.ne'] at hmul
    linarith

lemma projCrossNormInf_smul_le (c : ℂ) (M : Matrix (IL × IR) (IL × IR) ℂ) :
    projCrossNormInf (c • M) ≤ ‖c‖ * projCrossNormInf M := by
  by_cases hc : ‖c‖ = 0
  · have hc0 : c = 0 := norm_eq_zero.mp hc
    subst hc0; simp
  · have hcpos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨d, ⟨D, rfl⟩, hd⟩ := exists_lt_of_csInf_lt (projCrossNormInf_nonempty M)
      (show projCrossNormInf M < projCrossNormInf M + ε / ‖c‖ by linarith [div_pos hε hcpos])
    have hle := projCrossNormInf_le_decomp (D.smul c)
    have hcost : ∑ u : Fin (D.smul c).q, opNorm ((D.smul c).A u) * opNorm ((D.smul c).B u) =
        ‖c‖ * ∑ u : Fin D.q, opNorm (D.A u) * opNorm (D.B u) := by
      simp only [TensorDecomp.smul, opNorm_smul, Finset.mul_sum, mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left hd.le hcpos.le
    rw [mul_add, mul_div_cancel₀ _ hcpos.ne'] at hmul
    linarith

lemma projCrossNorm2_real_smul_le (r : ℝ) (M : Matrix (IL × IR) (IL × IR) ℂ) :
    projCrossNorm2 ((r : ℂ) • M) ≤ |r| * projCrossNorm2 M := by
  simpa [Complex.norm_real, Real.norm_eq_abs] using projCrossNorm2_smul_le (r : ℂ) M

lemma projCrossNormInf_real_smul_le (r : ℝ) (M : Matrix (IL × IR) (IL × IR) ℂ) :
    projCrossNormInf ((r : ℂ) • M) ≤ |r| * projCrossNormInf M := by
  simpa [Complex.norm_real, Real.norm_eq_abs] using projCrossNormInf_smul_le (r : ℂ) M

/-- Convenience: `‖M‖_{π,2}` is bounded by the Hilbert-Schmidt norm times `√card` or simply
    via left-basis expansion, giving finite-dimensional norm equivalence. -/
lemma projCrossNorm2_le_card_mul_hsNorm (M : Matrix (IL × IR) (IL × IR) ℂ) :
    projCrossNorm2 M ≤ (Fintype.card (IL × IL) : ℝ) * hsNorm M := by
  let D := TensorDecomp.ofLeftBasis M
  refine (projCrossNorm2_le_decomp D).trans ?_
  calc ∑ u : Fin D.q, hsNorm (D.A u) * hsNorm (D.B u)
      ≤ ∑ _u : Fin D.q, 1 * hsNorm M := Finset.sum_le_sum fun u _ => by
          have hA : hsNorm (D.A u) = 1 := hsNorm_unitMatrix _ _
          have hB : hsNorm (D.B u) ≤ hsNorm M := by
            have hsq : hsNorm (D.B u) ^ 2 ≤ hsNorm M ^ 2 := by
              rw [hsNorm_sq, hsNorm_sq]
              simp only [Fintype.sum_prod_type]
              set i0 := ((Fintype.equivFin (IL × IL)).symm u).1
              set j0 := ((Fintype.equivFin (IL × IL)).symm u).2
              change (∑ iR : IR, ∑ jR : IR, Complex.normSq (M (i0, iR) (j0, jR))) ≤ _
              calc ∑ iR : IR, ∑ jR : IR, Complex.normSq (M (i0, iR) (j0, jR))
                  ≤ ∑ iR : IR, ∑ jL : IL, ∑ jR : IR, Complex.normSq (M (i0, iR) (jL, jR)) :=
                    Finset.sum_le_sum fun iR _ =>
                      Finset.single_le_sum
                        (f := fun jL : IL => ∑ jR : IR, Complex.normSq (M (i0, iR) (jL, jR)))
                        (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
                        (Finset.mem_univ j0)
                _ ≤ ∑ iL : IL, ∑ iR : IR, ∑ jL : IL, ∑ jR : IR, Complex.normSq (M (iL, iR) (jL, jR)) :=
                    Finset.single_le_sum
                      (f := fun iL : IL => ∑ iR : IR, ∑ jL : IL, ∑ jR : IR, Complex.normSq (M (iL, iR) (jL, jR)))
                      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                        Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
                      (Finset.mem_univ i0)
            nlinarith [hsNorm_nonneg (D.B u), hsNorm_nonneg M]
          rw [hA]; linarith
    _ = (Fintype.card (IL × IL) : ℝ) * hsNorm M := by
          simp [D, TensorDecomp.ofLeftBasis, Finset.sum_const, nsmul_eq_mul]

lemma projCrossNorm2_le_card_mul_opNorm [Nonempty IL] [Nonempty IR]
    (M : Matrix (IL × IR) (IL × IR) ℂ) :
    projCrossNorm2 M ≤
      (Fintype.card (IL × IL) : ℝ) * Real.sqrt (Fintype.card (IL × IR) : ℝ) * opNorm M := by
  have hhs : hsNorm M ≤ Real.sqrt (Fintype.card (IL × IR) : ℝ) * opNorm M := by
    have h := hsNorm_mul_le_opNorm_hsNorm M (1 : Matrix (IL × IR) (IL × IR) ℂ)
    rw [Matrix.mul_one, hsNorm_one] at h
    linarith
  calc projCrossNorm2 M
      ≤ (Fintype.card (IL × IL) : ℝ) * hsNorm M := projCrossNorm2_le_card_mul_hsNorm M
    _ ≤ (Fintype.card (IL × IL) : ℝ) * (Real.sqrt (Fintype.card (IL × IR) : ℝ) * opNorm M) :=
        mul_le_mul_of_nonneg_left hhs (Nat.cast_nonneg _)
    _ = _ := by ring

end CrossNormDefs

/-! ### Singular Values, Operator-Schmidt Decomposition, Lemma 2, and Lemma 1 -/

section SchmidtAndLemmas

variable {IL IR : Type*} [Fintype IL] [DecidableEq IL] [Fintype IR] [DecidableEq IR]

/-- Singular values of the bipartite rearrangement `C = bipartiteRearrange M`,
    defined as `s_i = √(λ_i(C * Cᴴ))`. -/
noncomputable def opSchmidtVals (M : Matrix (IL × IR) (IL × IR) ℂ) : IL × IL → ℝ :=
  fun i => Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self (bipartiteRearrange M)).eigenvalues i)

lemma opSchmidtVals_nonneg (M : Matrix (IL × IR) (IL × IR) ℂ) (i : IL × IL) :
    0 ≤ opSchmidtVals M i :=
  Real.sqrt_nonneg _

lemma opSchmidtVals_sq (M : Matrix (IL × IR) (IL × IR) ℂ) (i : IL × IL) :
    opSchmidtVals M i ^ 2 =
      (Matrix.isHermitian_mul_conjTranspose_self (bipartiteRearrange M)).eigenvalues i :=
  Real.sq_sqrt ((Matrix.posSemidef_self_mul_conjTranspose _).eigenvalues_nonneg i)

lemma opSchmidtVals_sum_sq (M : Matrix (IL × IR) (IL × IR) ℂ) :
    ∑ i : IL × IL, opSchmidtVals M i ^ 2 = hsNorm M ^ 2 := by
  simp_rw [opSchmidtVals_sq]
  rw [eigenvalues_sum_eq_trace_re, ← hsNorm_sq_eq_trace_mul_conj_re, hsNorm_bipartiteRearrange]

/-- Lemma 2(i) (`lem:isit_norms`): `‖M‖_{π,2} = ∑ j, s_j` (sum of operator-Schmidt values). -/
theorem projCrossNorm2_eq_sum_opSchmidtVals (M : Matrix (IL × IR) (IL × IR) ℂ) :
    projCrossNorm2 M = ∑ i : IL × IL, opSchmidtVals M i := by
  set C := bipartiteRearrange M
  let hCC := Matrix.isHermitian_mul_conjTranspose_self C
  let U := hCC.eigenvectorUnitary
  let s := opSchmidtVals M
  -- Left singular vectors u_i = U e_i; unnormalized right singular vectors w_i = Cᴴ u_i
  -- satisfy w_iᴴ w_j = s_i² δ_{i,j} and C = ∑_i u_i w_iᴴ.
  let W : Matrix (IR × IR) (IL × IL) ℂ := Cᴴ * (U : Matrix (IL × IL) (IL × IL) ℂ)
  have hWW : Wᴴ * W = Matrix.diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) := by
    have h1 : Wᴴ * W = (U : Matrix (IL × IL) (IL × IL) ℂ)ᴴ * (C * Cᴴ) *
        (U : Matrix (IL × IL) (IL × IL) ℂ) := by
      simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1]
    conv_lhs => arg 1; arg 2; rw [hermitian_spectral_eq hCC]
    simp only [Matrix.mul_assoc, unitary_conjTranspose_mul U, Matrix.one_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, unitary_conjTranspose_mul U, Matrix.one_mul]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [s, opSchmidtVals_sq, hCC]
    · simp [Matrix.diagonal_apply_ne _ hij]
  -- Upper bound: operator-Schmidt decomposition of M
  have h_upper : projCrossNorm2 M ≤ ∑ i : IL × IL, s i := by
    let e : Fin (Fintype.card (IL × IL)) ≃ IL × IL := (Fintype.equivFin (IL × IL)).symm
    let A_op : Fin (Fintype.card (IL × IL)) → Matrix IL IL ℂ := fun u iL jL =>
      (U : Matrix (IL × IL) (IL × IL) ℂ) (iL, jL) (e u)
    let B_op : Fin (Fintype.card (IL × IL)) → Matrix IR IR ℂ := fun u iR jR =>
      star (W (iR, jR) (e u))
    have hdecomp : M = ∑ u : Fin (Fintype.card (IL × IL)), A_op u ⊗ₖ B_op u := by
      ext ⟨iL, iR⟩ ⟨jL, jR⟩
      have hUW : (U : Matrix (IL × IL) (IL × IL) ℂ) * Wᴴ = C := by
        simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          ← Matrix.mul_assoc, unitary_mul_conjTranspose U, Matrix.one_mul]
      have hentry := congrArg (fun X : Matrix (IL × IL) (IR × IR) ℂ => X (iL, jL) (iR, jR)) hUW.symm
      dsimp only at hentry
      change C (iL, jL) (iR, jR) = _
      rw [hentry]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
        Matrix.kroneckerMap_apply, A_op, B_op]
      exact (e.sum_comp (fun x => (U : Matrix (IL × IL) (IL × IL) ℂ) (iL, jL) x *
        star (W (iR, jR) x))).symm
    let D : TensorDecomp M := ⟨Fintype.card (IL × IL), A_op, B_op, hdecomp⟩
    refine (projCrossNorm2_le_decomp D).trans_eq ?_
    rw [← e.sum_comp (fun x => s x)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hA_norm : hsNorm (A_op u) = 1 := by
      have hsq : hsNorm (A_op u) ^ 2 = 1 := by
        rw [hsNorm_sq]
        have h1 := congrArg (fun X : Matrix (IL × IL) (IL × IL) ℂ => (X (e u) (e u)).re)
          (unitary_conjTranspose_mul U)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          Complex.re_sum, Complex.one_re] at h1
        rw [← Fintype.sum_prod_type' (fun iL jL => Complex.normSq (A_op u iL jL))]
        refine (Finset.sum_congr rfl fun x _ => ?_).trans h1
        exact (complex_star_mul_self_re _).symm
      nlinarith [hsNorm_nonneg (A_op u)]
    have hB_norm : hsNorm (B_op u) = s (e u) := by
      have hsq : hsNorm (B_op u) ^ 2 = s (e u) ^ 2 := by
        rw [hsNorm_sq]
        have h1 := congrArg (fun X : Matrix (IL × IL) (IL × IL) ℂ => (X (e u) (e u)).re) hWW
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
          Complex.re_sum, Complex.ofReal_re] at h1
        rw [← Fintype.sum_prod_type' (fun iR jR => Complex.normSq (B_op u iR jR))]
        refine (Finset.sum_congr rfl fun x _ => ?_).trans h1
        have hB : Complex.normSq (B_op u x.1 x.2) = Complex.normSq (W x (e u)) := by
          simp [B_op, Complex.normSq_conj]
        rw [hB]
        exact (complex_star_mul_self_re _).symm
      nlinarith [hsNorm_nonneg (B_op u), opSchmidtVals_nonneg M (e u)]
    rw [hA_norm, hB_norm, one_mul]
  -- Lower bound: partial isometry duality P = ∑_{s_i > 0} u_i (w_i / s_i)ᴴ satisfies ‖P‖_∞ ≤ 1
  -- and Re Tr(Pᴴ C) = ∑ s_i.
  have h_lower : ∑ i : IL × IL, s i ≤ projCrossNorm2 M := by
    let Q : Matrix (IR × IR) (IL × IL) ℂ := fun r i =>
      if s i = 0 then 0 else W r i / (s i : ℂ)
    let P : Matrix (IL × IL) (IR × IR) ℂ := (U : Matrix (IL × IL) (IL × IL) ℂ) * Qᴴ
    have hQQ : Qᴴ * Q = Matrix.diagonal (fun i => if s i = 0 then (0 : ℂ) else 1) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Q]
      have hsum : ∑ r : IR × IR,
          star (if s i = 0 then (0 : ℂ) else W r i / (s i : ℂ)) *
          (if s j = 0 then (0 : ℂ) else W r j / (s j : ℂ)) =
          if s i = 0 ∨ s j = 0 then 0 else
            (∑ r : IR × IR, star (W r i) * W r j) / ((s i : ℂ) * (s j : ℂ)) := by
        by_cases hi : s i = 0
        · simp [hi]
        · by_cases hj : s j = 0
          · simp [hj]
          · simp only [hi, hj, or_self, ↓reduceIte]
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
            ring
      rw [hsum]
      have hwij := congrArg (fun X : Matrix (IL × IL) (IL × IL) ℂ => X i j) hWW
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hwij
      rw [hwij]
      by_cases hij : i = j
      · subst hij
        by_cases hi : s i = 0
        · simp [hi]
        · simp only [hi, or_self, ↓reduceIte, Matrix.diagonal_apply_eq]
          have hsne : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
          push_cast; field_simp [hsne]; ring
      · simp [Matrix.diagonal_apply_ne _ hij]
    have hP_norm : opNorm P ≤ 1 := by
      refine opNorm_le_of_mulVec P zero_le_one fun x => ?_
      have hsq : ‖Matrix.toEuclideanLin P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        have hPP : P * Pᴴ = (U : Matrix (IL × IL) (IL × IL) ℂ) *
            Matrix.diagonal (fun i => if s i = 0 then (0 : ℂ) else 1) *
            (U : Matrix (IL × IL) (IL × IL) ℂ)ᴴ := by
          simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Qᴴ, hQQ]
        have hPP_le : opNorm (P * Pᴴ) ≤ 1 := by
          rw [hPP, opNorm_unitary_right _ ⟨_, unitary_conjTranspose_mem U⟩, opNorm_unitary_left U]
          refine opNorm_diagonal_le _ zero_le_one fun i => ?_
          by_cases hi : s i = 0 <;> simp [hi]
        have hP_le : opNorm Pᴴ ≤ 1 := by
          have : ∀ y : EuclideanSpace ℂ (IL × IL), ‖Matrix.toEuclideanLin Pᴴ y‖ ^ 2 ≤ ‖y‖ ^ 2 := fun y => by
            calc ‖Matrix.toEuclideanLin Pᴴ y‖ ^ 2
                = (@inner ℂ _ _ (Matrix.toEuclideanLin Pᴴ y) (Matrix.toEuclideanLin Pᴴ y)).re :=
                    (euclidean_inner_self_re _).symm
              _ = (@inner ℂ _ _ y (Matrix.toEuclideanLin (P * Pᴴ) y)).re := by
                    rw [euclidean_inner_mulVec]
                    have hvec : Matrix.toEuclideanLin Pᴴᴴ (Matrix.toEuclideanLin Pᴴ y) =
                        Matrix.toEuclideanLin (P * Pᴴ) y := by
                      ext i
                      simp only [Matrix.conjTranspose_conjTranspose, Matrix.toEuclideanLin_apply,
                        Equiv.apply_symm_apply, Matrix.mulVec_mulVec]
                    rw [hvec, ← inner_conj_symm]
                    simp [Complex.conj_re]
              _ ≤ ‖@inner ℂ _ _ y (Matrix.toEuclideanLin (P * Pᴴ) y)‖ := complex_re_le_norm _
              _ ≤ ‖y‖ * ‖Matrix.toEuclideanLin (P * Pᴴ) y‖ := norm_inner_le_norm _ _
              _ ≤ ‖y‖ * (opNorm (P * Pᴴ) * ‖y‖) :=
                    mul_le_mul_of_nonneg_left (opNorm_mulVec_le _ y) (norm_nonneg y)
              _ ≤ ‖y‖ * (1 * ‖y‖) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPP_le (norm_nonneg y)) (norm_nonneg y)
              _ = ‖y‖ ^ 2 := by ring
          exact opNorm_le_of_mulVec Pᴴ zero_le_one fun y => by
            nlinarith [this y, norm_nonneg (Matrix.toEuclideanLin Pᴴ y), norm_nonneg y]
        rw [opNorm_conjTranspose] at hP_le
        have := opNorm_mulVec_le P x
        nlinarith [this, mul_le_mul_of_nonneg_right hP_le (norm_nonneg x),
          norm_nonneg (Matrix.toEuclideanLin P x), norm_nonneg x]
      nlinarith [norm_nonneg (Matrix.toEuclideanLin P x), norm_nonneg x]
    have htr_P_C : (Pᴴ * C).trace.re = ∑ i : IL × IL, s i := by
      have h1 : Pᴴ * C = Q * Wᴴ := by
        simp only [P, W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
      have hWQ : (Wᴴ * Q).trace = ∑ i : IL × IL, (s i : ℂ) := by
        simp only [Matrix.trace, Matrix.diag]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Q]
        by_cases hi : s i = 0
        · simp [hi]
        · simp only [hi, ↓reduceIte, mul_div_assoc']
          rw [← Finset.sum_div]
          have hww := congrArg (fun X : Matrix (IL × IL) (IL × IL) ℂ => X i i) hWW
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq] at hww
          rw [hww]
          have hsne : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
          push_cast; field_simp [hsne]; ring
      rw [hWQ]
      simp [Complex.re_sum]
    refine le_projCrossNorm2_of_forall fun D => ?_
    rw [← htr_P_C]
    have hC_sum : C = ∑ u : Fin D.q, bipartiteRearrange (D.A u ⊗ₖ D.B u) := by
      show bipartiteRearrange M = _
      conv_lhs => rw [D.eq_sum]
      ext ⟨iL, jL⟩ ⟨iR, jR⟩
      simp [bipartiteRearrange, Matrix.sum_apply]
    rw [hC_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    let a_vec : EuclideanSpace ℂ (IL × IL) :=
      (WithLp.equiv 2 (IL × IL → ℂ)).symm (fun x => D.A u x.1 x.2)
    let b_vec : EuclideanSpace ℂ (IR × IR) :=
      (WithLp.equiv 2 (IR × IR → ℂ)).symm (fun y => star (D.B u y.1 y.2))
    have ha : ‖a_vec‖ = hsNorm (D.A u) := by
      have hsq : ‖a_vec‖ ^ 2 = hsNorm (D.A u) ^ 2 := by
        rw [euclidean_norm_sq, hsNorm_sq, Fintype.sum_prod_type]; rfl
      nlinarith [norm_nonneg a_vec, hsNorm_nonneg (D.A u)]
    have hb : ‖b_vec‖ = hsNorm (D.B u) := by
      have hsq : ‖b_vec‖ ^ 2 = hsNorm (D.B u) ^ 2 := by
        rw [euclidean_norm_sq, hsNorm_sq, Fintype.sum_prod_type]
        simp [b_vec, Complex.normSq_conj]
      nlinarith [norm_nonneg b_vec, hsNorm_nonneg (D.B u)]
    calc (Pᴴ * bipartiteRearrange (D.A u ⊗ₖ D.B u)).trace.re
        = (∑ x : IL × IL, ∑ y : IR × IR, star (P x y) * (D.A u x.1 x.2 * D.B u y.1 y.2)).re := by
            congr 1
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
              bipartiteRearrange_kronecker]
            exact Finset.sum_comm
      _ = (@inner ℂ _ _ (Matrix.toEuclideanLin P b_vec) a_vec).re := by
            congr 1
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp only [dotProduct]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hx : star ((WithLp.equiv 2 (IL × IL → ℂ)) (Matrix.toEuclideanLin P b_vec)) x =
                ∑ y : IR × IR, star (P x y) * D.B u y.1 y.2 := by
              change star (∑ y : IR × IR, P x y * star (D.B u y.1 y.2)) = _
              simp [star_sum, StarMul.star_mul, mul_comm]
            rw [hx, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => by
              have ha_eq : (WithLp.equiv 2 (IL × IL → ℂ)) a_vec x = D.A u x.1 x.2 := rfl
              rw [ha_eq]; ring
      _ ≤ ‖@inner ℂ _ _ (Matrix.toEuclideanLin P b_vec) a_vec‖ := complex_re_le_norm _
      _ ≤ ‖Matrix.toEuclideanLin P b_vec‖ * ‖a_vec‖ := norm_inner_le_norm _ _
      _ ≤ (opNorm P * ‖b_vec‖) * ‖a_vec‖ :=
            mul_le_mul_of_nonneg_right (opNorm_mulVec_le P b_vec) (norm_nonneg a_vec)
      _ ≤ (1 * ‖b_vec‖) * ‖a_vec‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP_norm (norm_nonneg b_vec))
              (norm_nonneg a_vec)
      _ = hsNorm (D.A u) * hsNorm (D.B u) := by rw [one_mul, ha, hb, mul_comm]
  exact le_antisymm h_upper h_lower

/-- Lemma 2(iii) (`lem:isit_norms`): the eigenvalue multiset of `ρ_{L L̄}` coincides with
    the multiset `{s_i² / Z_β(H)}` of normalized squared operator-Schmidt values of `A_β`,
    and hence `S_α(Ψ_β; L L̄) = S_α(p)` for all `α ∈ (0, ∞]`. -/
lemma purifiedMarginalLL_eigenvalues_multiset [Nonempty IL] [Nonempty IR]
    {H : Matrix (IL × IR) (IL × IR) ℂ} (_hH : H.IsHermitian) (β : ℝ) :
    Multiset.map (purifiedMarginalLL_isHermitian H β).eigenvalues Finset.univ.val =
      Multiset.map (fun i => opSchmidtVals (A_beta H β) i ^ 2 / Z_beta H β) Finset.univ.val := by
  set C := bipartiteRearrange (A_beta H β)
  let hCC := Matrix.isHermitian_mul_conjTranspose_self C
  let hρ := purifiedMarginalLL_isHermitian H β
  have hspec_eq : purifiedMarginalLL H β =
      (hCC.eigenvectorUnitary : Matrix (IL × IL) (IL × IL) ℂ) *
      Matrix.diagonal (fun i => ((hCC.eigenvalues i / Z_beta H β : ℝ) : ℂ)) *
      (hCC.eigenvectorUnitary : Matrix (IL × IL) (IL × IL) ℂ)ᴴ := by
    unfold purifiedMarginalLL
    conv_lhs => arg 2; rw [hermitian_spectral_eq hCC]
    calc ((Z_beta H β : ℂ)⁻¹) • ((hCC.eigenvectorUnitary : Matrix (IL × IL) (IL × IL) ℂ) *
            Matrix.diagonal (fun i => (hCC.eigenvalues i : ℂ)) *
            (hCC.eigenvectorUnitary : Matrix (IL × IL) (IL × IL) ℂ)ᴴ)
        = (hCC.eigenvectorUnitary : Matrix (IL × IL) (IL × IL) ℂ) *
            (((Z_beta H β : ℂ)⁻¹) • Matrix.diagonal (fun i => (hCC.eigenvalues i : ℂ))) *
            (hCC.eigenvectorUnitary : Matrix (IL × IL) (IL × IL) ℂ)ᴴ := by
            rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = _ := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [Matrix.diagonal_apply_eq]; ring
            · simp [Matrix.diagonal_apply_ne _ hij]
  have hpoly1 : (purifiedMarginalLL H β).charpoly =
      ∏ i : IL × IL, (Polynomial.X - Polynomial.C (hρ.eigenvalues i : ℂ)) :=
    hermitian_charpoly_eq hρ
  have hpoly2 : (purifiedMarginalLL H β).charpoly =
      ∏ i : IL × IL, (Polynomial.X - Polynomial.C ((hCC.eigenvalues i / Z_beta H β : ℝ) : ℂ)) := by
    rw [hspec_eq]
    exact unitary_conj_diagonal_charpoly hCC.eigenvectorUnitary _
  have hroots : (∏ i : IL × IL, (Polynomial.X - Polynomial.C (hρ.eigenvalues i : ℂ))).roots =
      (∏ i : IL × IL, (Polynomial.X - Polynomial.C ((hCC.eigenvalues i / Z_beta H β : ℝ) : ℂ))).roots := by
    rw [← hpoly1, hpoly2]
  have hr1 : (∏ i : IL × IL, (Polynomial.X - Polynomial.C (hρ.eigenvalues i : ℂ))).roots =
      Multiset.map (fun i => (hρ.eigenvalues i : ℂ)) Finset.univ.val := by
    rw [Polynomial.roots_prod]
    · simp [Polynomial.roots_X_sub_C]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _
  have hr2 : (∏ i : IL × IL, (Polynomial.X - Polynomial.C ((hCC.eigenvalues i / Z_beta H β : ℝ) : ℂ))).roots =
      Multiset.map (fun i => ((hCC.eigenvalues i / Z_beta H β : ℝ) : ℂ)) Finset.univ.val := by
    rw [Polynomial.roots_prod]
    · simp [Polynomial.roots_X_sub_C]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _
  rw [hr1, hr2] at hroots
  have hre := congrArg (Multiset.map Complex.re) hroots
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hre
  refine hre.trans ?_
  congr 1; funext i; rw [opSchmidtVals_sq]

/-- Lemma 2(iii) (`lem:isit_norms`): exact Rényi entropy in terms of operator-Schmidt weights. -/
theorem purifiedRenyi_eq_opSchmidtWeights [Nonempty IL] [Nonempty IR]
    {H : Matrix (IL × IR) (IL × IR) ℂ} (hH : H.IsHermitian) (β α : ℝ) :
    purifiedRenyi H β α =
      renyiEntropy α (fun i => opSchmidtVals (A_beta H β) i ^ 2 / Z_beta H β) := by
  have hm := purifiedMarginalLL_eigenvalues_multiset hH β
  unfold purifiedRenyi renyiEntropy
  split_ifs with h1
  · congr 1
    have hmap := congrArg (fun ms => (Multiset.map (fun x => if x = 0 then (0 : ℝ) else x * Real.log x) ms).sum) hm
    simp only [Multiset.map_map, Function.comp_def] at hmap
    simpa only [Finset.sum_eq_multiset_sum] using hmap
  · congr 2
    have hmap := congrArg (fun ms => (Multiset.map (fun x => x ^ α) ms).sum) hm
    simp only [Multiset.map_map, Function.comp_def] at hmap
    simpa only [Finset.sum_eq_multiset_sum] using hmap

/-- Exact `S_{1/2}` formula via operator-Schmidt values (permutation-invariant!). -/
lemma purifiedRenyi_half_eq_sum_opSchmidtVals [Nonempty IL] [Nonempty IR]
    {H : Matrix (IL × IR) (IL × IR) ℂ} (hH : H.IsHermitian) (β : ℝ) :
    purifiedRenyi H β (1 / 2) =
      2 * Real.log ((∑ i : IL × IL, opSchmidtVals (A_beta H β) i) / Real.sqrt (Z_beta H β)) := by
  rw [purifiedRenyi_eq_opSchmidtWeights hH β (1 / 2), renyiEntropy_half]
  congr 2
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (opSchmidtVals_nonneg _ _)]

/-- Lemma 1 (`lem:isit_schmidt_entropy`): Exact projective-norm formula at `α = 1/2`. -/
theorem lem_schmidt_entropy [Nonempty IL] [Nonempty IR]
    {H : Matrix (IL × IR) (IL × IR) ℂ} (hH : H.IsHermitian) (β : ℝ) :
    purifiedRenyi H β (1 / 2) =
      2 * Real.log (projCrossNorm2 (A_beta H β) / Real.sqrt (Z_beta H β)) := by
  rw [purifiedRenyi_half_eq_sum_opSchmidtVals hH β, projCrossNorm2_eq_sum_opSchmidtVals]

end SchmidtAndLemmas

end PurifiedGibbs
