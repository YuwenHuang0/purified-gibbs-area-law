import PurifiedGibbs.SpectralBounds

/-!
# PurifiedGibbs.LocalAreaLaws

Formalizes:
- Heterogeneous qudit `LocalHamiltonian n m d k` (each site `v : Fin n` has local dimension
  `2 ≤ siteDim v ≤ d`; each `k`-local Hermitian term acts on `X ℓ : Finset (Fin n)` with
  `1 ≤ (X ℓ).card ≤ k`, identity outside `X ℓ`).
- Bipartition `L | R` (`R = Lᶜ`), crossing index set `crossingSet L` (`𝒞(L)`),
  crossing interaction `crossingOp L` (`V`), and crossing strength `crossingStrength L` (`λ_H(L)`, Eq. (1)).
- **Definition 1** (`IsStrengthControlled`, `IsStrengthControlledInf`, `def:isit_area_law`):
  Strength-controlled area law independent of `n`, `m`, and interaction-graph topology.
- **Theorem 3** (`thm_local`, `thm:isit_local`):
  `‖V‖_{π,∞} ≤ d^{2 · ⌊k / 2⌋} · λ_H(L)`.
- **Corollary 2** (`cor_area`, `cor_area_inf`, `cor:isit_area`):
  - `S_α(Ψ_β; L L̄) ≤ β · (d^{2 · ⌊k/2⌋} + 1) · λ_H(L)` for `α ∈ [1/2, ∞]`
  - `S_α(Ψ_β; L L̄) ≤ (α · β / (α - 1)) · λ_H(L)` for `1 < α < ∞`
  - `S_∞(Ψ_β; L L̄) ≤ β · λ_H(L)` at `α = ∞`.
- **Example 1** (`example_tfim`, `ex:isit_chain`):
  1D transverse-field Ising model with `λ_H(L) = J` and `‖V‖_{π,∞} = ‖V‖_∞ = J`.
-/

open scoped BigOperators Matrix Kronecker ComplexOrder
open Matrix Complex
set_option linter.unusedSectionVars false

namespace PurifiedGibbs

/-! ### 1. Heterogeneous Qudit Local Hamiltonians -/

/-- Basis index space of a subset `S ⊆ Fin n` of qudits with local dimensions `siteDim`. -/
abbrev SubSpace {n : ℕ} (siteDim : Fin n → ℕ) (S : Finset (Fin n)) :=
  ∀ v : S, Fin (siteDim v.1)

/-- Full Hilbert-space basis index type for `n` qudits. -/
abbrev FullSpace {n : ℕ} (siteDim : Fin n → ℕ) :=
  ∀ v : Fin n, Fin (siteDim v)

instance instNonemptySubSpace {n : ℕ} (siteDim : Fin n → ℕ) (hd : ∀ v, 2 ≤ siteDim v)
    (S : Finset (Fin n)) : Nonempty (SubSpace siteDim S) :=
  ⟨fun v => ⟨0, by have := hd v.1; omega⟩⟩

instance instNonemptyFullSpace {n : ℕ} (siteDim : Fin n → ℕ) (hd : ∀ v, 2 ≤ siteDim v) :
    Nonempty (FullSpace siteDim) :=
  ⟨fun v => ⟨0, by have := hd v; omega⟩⟩

/-- Canonical splitting equivalence `FullSpace siteDim ≃ SubSpace siteDim L × SubSpace siteDim Lᶜ`. -/
def splitSpaceEquiv {n : ℕ} (siteDim : Fin n → ℕ) (L : Finset (Fin n)) :
    FullSpace siteDim ≃ SubSpace siteDim L × SubSpace siteDim Lᶜ where
  toFun f := (fun v => f v.1, fun v => f v.1)
  invFun p v := if h : v ∈ L then p.1 ⟨v, h⟩ else p.2 ⟨v, Finset.mem_compl.mpr h⟩
  left_inv f := by funext v; by_cases h : v ∈ L <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · funext ⟨v, hv⟩; simp [hv]
    · funext ⟨v, hv⟩; simp [Finset.mem_compl.mp hv]

@[simp] lemma splitSpaceEquiv_apply {n : ℕ} (siteDim : Fin n → ℕ) (L : Finset (Fin n))
    (f : FullSpace siteDim) :
    splitSpaceEquiv siteDim L f = (fun v : L => f v.1, fun v : ↥(Lᶜ) => f v.1) := rfl

@[simp] lemma splitSpaceEquiv_symm_apply {n : ℕ} (siteDim : Fin n → ℕ) (L : Finset (Fin n))
    (p : SubSpace siteDim L × SubSpace siteDim Lᶜ) (v : Fin n) :
    (splitSpaceEquiv siteDim L).symm p v =
      if h : v ∈ L then p.1 ⟨v, h⟩ else p.2 ⟨v, Finset.mem_compl.mpr h⟩ := rfl

/-- Embed a local operator on `S ⊆ Fin n` as a full operator by tensoring with identity on `Sᶜ`. -/
def embedLocal {n : ℕ} (siteDim : Fin n → ℕ) (S : Finset (Fin n))
    (h : Matrix (SubSpace siteDim S) (SubSpace siteDim S) ℂ) :
    Matrix (FullSpace siteDim) (FullSpace siteDim) ℂ :=
  fun f g =>
    if ∀ v : Fin n, v ∉ S → f v = g v then
      h (fun v => f v.1) (fun v => g v.1)
    else 0

lemma embedLocal_isHermitian {n : ℕ} (siteDim : Fin n → ℕ) (S : Finset (Fin n))
    {h : Matrix (SubSpace siteDim S) (SubSpace siteDim S) ℂ} (hh : h.IsHermitian) :
    (embedLocal siteDim S h).IsHermitian := by
  ext f g
  simp only [embedLocal, Matrix.conjTranspose_apply]
  have hiff : (∀ v : Fin n, v ∉ S → g v = f v) ↔ (∀ v : Fin n, v ∉ S → f v = g v) :=
    ⟨fun h' v hv => (h' v hv).symm, fun h' v hv => (h' v hv).symm⟩
  by_cases hc : ∀ v : Fin n, v ∉ S → f v = g v
  · rw [if_pos (hiff.mpr hc), if_pos hc]
    exact congrArg (fun M : Matrix (SubSpace siteDim S) (SubSpace siteDim S) ℂ =>
      M (fun v => f v.1) (fun v => g v.1)) hh.eq
  · rw [if_neg (mt hiff.mp hc), if_neg hc, star_zero]

/-- Operator norm is preserved by `embedLocal`. -/
lemma opNorm_embedLocal_le {n : ℕ} (siteDim : Fin n → ℕ) (S : Finset (Fin n))
    (h : Matrix (SubSpace siteDim S) (SubSpace siteDim S) ℂ) :
    opNorm (embedLocal siteDim S h) ≤ opNorm h := by
  let e := splitSpaceEquiv siteDim S
  let M : Matrix (SubSpace siteDim S × SubSpace siteDim Sᶜ)
      (SubSpace siteDim S × SubSpace siteDim Sᶜ) ℂ := h ⊗ₖ (1 : Matrix (SubSpace siteDim Sᶜ) (SubSpace siteDim Sᶜ) ℂ)
  have hre : embedLocal siteDim S h = Matrix.reindex e.symm e.symm M := by
    ext f g
    simp only [embedLocal, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      M, Matrix.kroneckerMap_apply, Matrix.one_apply, e, splitSpaceEquiv_apply]
    have hiff : (fun v : ↥(Sᶜ) => f v.1) = (fun v : ↥(Sᶜ) => g v.1) ↔
        (∀ v : Fin n, v ∉ S → f v = g v) := by
      constructor
      · intro he v hv; exact congrFun he ⟨v, Finset.mem_compl.mpr hv⟩
      · intro he; funext ⟨v, hv⟩; exact he v (Finset.mem_compl.mp hv)
    by_cases hc : ∀ v : Fin n, v ∉ S → f v = g v
    · rw [if_pos hc, if_pos (hiff.mpr hc), mul_one]
    · rw [if_neg hc, if_neg (mt hiff.mp hc), mul_zero]
  rw [hre, opNorm_reindex]
  exact (opNorm_kronecker_le h 1).trans (by nlinarith [opNorm_one_le (m := SubSpace siteDim Sᶜ), opNorm_nonneg h])

lemma opNorm_embedLocal_eq {n : ℕ} (siteDim : Fin n → ℕ) (hd : ∀ v, 2 ≤ siteDim v)
    (S : Finset (Fin n)) (h : Matrix (SubSpace siteDim S) (SubSpace siteDim S) ℂ) :
    opNorm (embedLocal siteDim S h) = opNorm h := by
  apply le_antisymm (opNorm_embedLocal_le siteDim S h)
  -- Reverse inequality: embed any vector `x` on `S` tensored with a basis vector `e_0` on `Sᶜ`.
  obtain ⟨c0⟩ := instNonemptySubSpace siteDim hd Sᶜ
  let e := splitSpaceEquiv siteDim S
  refine opNorm_le_of_mulVec h (opNorm_nonneg (embedLocal siteDim S h)) fun x => ?_
  let y : EuclideanSpace ℂ (FullSpace siteDim) :=
    WithLp.equiv 2 _ |>.symm (fun f => if (e f).2 = c0 then x (e f).1 else 0)
  have hy_val : ∀ (a' : SubSpace siteDim S) (b' : SubSpace siteDim Sᶜ),
      (WithLp.equiv 2 (FullSpace siteDim → ℂ)) y (e.symm (a', b')) =
        if b' = c0 then (WithLp.equiv 2 (SubSpace siteDim S → ℂ)) x a' else 0 := fun a' b' => by
    change (if (e (e.symm (a', b'))).2 = c0 then x (e (e.symm (a', b'))).1 else 0) = _
    rw [e.apply_symm_apply]; rfl
  have hy_norm : ‖y‖ = ‖x‖ := by
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [euclidean_norm_sq, euclidean_norm_sq,
        ← e.symm.sum_comp (fun f => Complex.normSq (y f)), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single c0]
      · have := hy_val a c0; simp only [if_true] at this
        change Complex.normSq ((WithLp.equiv 2 (FullSpace siteDim → ℂ)) y (e.symm (a, c0))) = _
        rw [this]; rfl
      · intro b _ hb
        have := hy_val a b; simp only [if_neg hb] at this
        change Complex.normSq ((WithLp.equiv 2 (FullSpace siteDim → ℂ)) y (e.symm (a, b))) = 0
        rw [this, Complex.normSq_zero]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    nlinarith [norm_nonneg y, norm_nonneg x]
  have hAy_norm : ‖Matrix.toEuclideanLin (embedLocal siteDim S h) y‖ = ‖Matrix.toEuclideanLin h x‖ := by
    have hsq : ‖Matrix.toEuclideanLin (embedLocal siteDim S h) y‖ ^ 2 =
        ‖Matrix.toEuclideanLin h x‖ ^ 2 := by
      rw [euclidean_norm_sq, euclidean_norm_sq,
        ← e.symm.sum_comp (fun f => Complex.normSq (Matrix.toEuclideanLin (embedLocal siteDim S h) y f)),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single c0]
      · congr 1
        simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
          WithLp.equiv_symm_pi_apply]
        rw [← e.symm.sum_comp (fun g => embedLocal siteDim S h (e.symm (a, c0)) g *
          (WithLp.equiv 2 (FullSpace siteDim → ℂ)) y g), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single c0]
        · have hc : ∀ v : Fin n, v ∉ S → (e.symm (a, c0)) v = (e.symm (a', c0)) v := fun v hv => by
            simp [e, hv]
          rw [embedLocal, if_pos hc, hy_val a' c0, if_pos rfl]
          congr 1
          congr 1 <;> (funext ⟨v, hv⟩; simp [e, hv])
        · intro b' _ hb'
          rw [hy_val a' b', if_neg hb', mul_zero]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · intro b _ hb
        have hz : Matrix.toEuclideanLin (embedLocal siteDim S h) y (e.symm (a, b)) = 0 := by
          simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, WithLp.equiv_symm_pi_apply]
          rw [← e.symm.sum_comp (fun g => embedLocal siteDim S h (e.symm (a, b)) g *
            (WithLp.equiv 2 (FullSpace siteDim → ℂ)) y g), Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => ?_
          by_cases hb' : b' = c0
          · rw [hb']
            have hnot : ¬∀ v : Fin n, v ∉ S → (e.symm (a, b)) v = (e.symm (a', c0)) v := by
              intro hall; apply hb; funext ⟨v, hv⟩
              have hv' := hall v (Finset.mem_compl.mp hv)
              simpa [e, Finset.mem_compl.mp hv] using hv'
            rw [embedLocal, if_neg hnot, zero_mul]
          · rw [hy_val a' b', if_neg hb', mul_zero]
        rw [hz, Complex.normSq_zero]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    nlinarith [norm_nonneg (Matrix.toEuclideanLin (embedLocal siteDim S h) y),
      norm_nonneg (Matrix.toEuclideanLin h x)]
  rw [← hAy_norm, ← hy_norm]
  exact opNorm_mulVec_le (embedLocal siteDim S h) y

/-- Cardinality of `SubSpace siteDim S` is at most `d ^ S.card`. -/
lemma card_subSpace_le {n d : ℕ} (siteDim : Fin n → ℕ) (hupper : ∀ v, siteDim v ≤ d)
    (S : Finset (Fin n)) :
    Fintype.card (SubSpace siteDim S) ≤ d ^ S.card := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  calc ∏ v : S, siteDim v.1 ≤ ∏ _v : S, d :=
        Finset.prod_le_prod' fun v _ => hupper v.1
    _ = d ^ S.card := by simp [Finset.prod_const]

/-- A `k`-local Hermitian Hamiltonian on `n` qudits of local dimension in `[2, d]`,
    with `m ≥ 1` terms. -/
structure LocalHamiltonian (n m d k : ℕ) where
  hn : 1 ≤ n
  hm : 1 ≤ m
  hd : 2 ≤ d
  hk : 1 ≤ k ∧ k ≤ n
  siteDim : Fin n → ℕ
  siteDim_bounds : ∀ v : Fin n, 2 ≤ siteDim v ∧ siteDim v ≤ d
  support : Fin m → Finset (Fin n)
  support_card : ∀ ℓ : Fin m, 1 ≤ (support ℓ).card ∧ (support ℓ).card ≤ k
  localTerm : ∀ ℓ : Fin m, Matrix (SubSpace siteDim (support ℓ)) (SubSpace siteDim (support ℓ)) ℂ
  localTerm_herm : ∀ ℓ : Fin m, (localTerm ℓ).IsHermitian

instance LocalHamiltonian.instNonemptySubSpace {n m d k : ℕ}
    (H : LocalHamiltonian n m d k) (S : Finset (Fin n)) :
    Nonempty (SubSpace H.siteDim S) :=
  PurifiedGibbs.instNonemptySubSpace H.siteDim (fun v => (H.siteDim_bounds v).1) S

namespace LocalHamiltonian

variable {n m d k : ℕ} (H : LocalHamiltonian n m d k)

/-- Full embedded term `h_ℓ ∈ ℒ_Herm(ℋ)`. -/
noncomputable def term (ℓ : Fin m) : Matrix (FullSpace H.siteDim) (FullSpace H.siteDim) ℂ :=
  embedLocal H.siteDim (H.support ℓ) (H.localTerm ℓ)

lemma term_isHermitian (ℓ : Fin m) : (H.term ℓ).IsHermitian :=
  embedLocal_isHermitian _ _ (H.localTerm_herm ℓ)

/-- Full Hamiltonian `H = ∑_{ℓ=1}^m h_ℓ`. -/
noncomputable def fullOp : Matrix (FullSpace H.siteDim) (FullSpace H.siteDim) ℂ :=
  ∑ ℓ : Fin m, H.term ℓ

lemma fullOp_isHermitian : H.fullOp.IsHermitian := by
  unfold fullOp
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun ℓ _ => (H.term_isHermitian ℓ).eq

/-- Bipartite view of a term across `L | Lᶜ`. -/
noncomputable def bipartTerm (L : Finset (Fin n)) (ℓ : Fin m) :
    Matrix (SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ)
      (SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ) ℂ :=
  Matrix.reindex (splitSpaceEquiv H.siteDim L) (splitSpaceEquiv H.siteDim L) (H.term ℓ)

/-- Bipartite view of the full Hamiltonian across `L | Lᶜ`. -/
noncomputable def bipartOp (L : Finset (Fin n)) :
    Matrix (SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ)
      (SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ) ℂ :=
  Matrix.reindex (splitSpaceEquiv H.siteDim L) (splitSpaceEquiv H.siteDim L) H.fullOp

lemma bipartOp_isHermitian (L : Finset (Fin n)) : (H.bipartOp L).IsHermitian := by
  ext p q
  simp only [bipartOp, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact congrArg (fun M : Matrix _ _ ℂ => M _ _) H.fullOp_isHermitian.eq

/-- Crossing index set `𝒞(L) = {ℓ | X_ℓ ∩ L ≠ ∅ ∧ X_ℓ ∩ R ≠ ∅}`. -/
def crossingSet (L : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun ℓ => (H.support ℓ ∩ L).Nonempty ∧ (H.support ℓ ∩ Lᶜ).Nonempty

/-- Crossing interaction operator `V = ∑_{ℓ ∈ 𝒞(L)} h_ℓ` viewed on `ℋ_L ⊗ ℋ_R`. -/
noncomputable def crossingOp (L : Finset (Fin n)) :
    Matrix (SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ)
      (SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ) ℂ :=
  ∑ ℓ ∈ H.crossingSet L, H.bipartTerm L ℓ

lemma crossingOp_isHermitian (L : Finset (Fin n)) : (H.crossingOp L).IsHermitian := by
  unfold crossingOp
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  ext p q
  simp only [bipartTerm, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact congrArg (fun M : Matrix _ _ ℂ => M _ _) (H.term_isHermitian ℓ).eq

/-- Eq. (1): Crossing strength `λ_H(L) = ∑_{ℓ ∈ 𝒞(L)} ‖h_ℓ‖_∞`. -/
noncomputable def crossingStrength (L : Finset (Fin n)) : ℝ :=
  ∑ ℓ ∈ H.crossingSet L, opNorm (H.bipartTerm L ℓ)

lemma crossingStrength_nonneg (L : Finset (Fin n)) : 0 ≤ H.crossingStrength L :=
  Finset.sum_nonneg fun _ _ => opNorm_nonneg _

lemma crossingStrength_eq_sum_local (L : Finset (Fin n)) :
    H.crossingStrength L = ∑ ℓ ∈ H.crossingSet L, opNorm (H.localTerm ℓ) := by
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  unfold bipartTerm term
  rw [opNorm_reindex, opNorm_embedLocal_eq _ (fun v => (H.siteDim_bounds v).1)]

lemma opNorm_crossingOp_le (L : Finset (Fin n)) :
    opNorm (H.crossingOp L) ≤ H.crossingStrength L := by
  unfold crossingOp crossingStrength
  have hsum : ∀ s : Finset (Fin m),
      opNorm (∑ ℓ ∈ s, H.bipartTerm L ℓ) ≤ ∑ ℓ ∈ s, opNorm (H.bipartTerm L ℓ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      let ι := SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ
      refine opNorm_le_of_mulVec (0 : Matrix ι ι ℂ) le_rfl fun x => ?_
      have : ‖Matrix.toEuclideanLin (0 : Matrix ι ι ℂ) x‖ = 0 := by
        have hsq : ‖Matrix.toEuclideanLin (0 : Matrix ι ι ℂ) x‖ ^ 2 = 0 := by
          rw [euclidean_norm_sq]; simp [Matrix.toEuclideanLin_apply]
        nlinarith [norm_nonneg (Matrix.toEuclideanLin (0 : Matrix ι ι ℂ) x)]
      simp [this]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (opNorm_add_le _ _).trans (add_le_add_left ih _)
  exact hsum _

/-- Internal left-side terms form `H_L`, internal right-side terms form `H_R`, and
    `decoupledOp H_L H_R + crossingOp L = bipartOp L`! -/
noncomputable def internalLeftOp (L : Finset (Fin n)) :
    Matrix (SubSpace H.siteDim L) (SubSpace H.siteDim L) ℂ :=
  ∑ ℓ ∈ Finset.univ.filter (fun ℓ => H.support ℓ ⊆ L),
    fun a b => H.bipartTerm L ℓ (a, fun v => ⟨0, by have := (H.siteDim_bounds v.1).1; omega⟩)
      (b, fun v => ⟨0, by have := (H.siteDim_bounds v.1).1; omega⟩)

noncomputable def internalRightOp (L : Finset (Fin n)) :
    Matrix (SubSpace H.siteDim Lᶜ) (SubSpace H.siteDim Lᶜ) ℂ :=
  ∑ ℓ ∈ Finset.univ.filter (fun ℓ => H.support ℓ ⊆ Lᶜ),
    fun a b => H.bipartTerm L ℓ (fun v => ⟨0, by have := (H.siteDim_bounds v.1).1; omega⟩, a)
      (fun v => ⟨0, by have := (H.siteDim_bounds v.1).1; omega⟩, b)

lemma bipartTerm_eq_left_kron (L : Finset (Fin n)) {ℓ : Fin m} (hsub : H.support ℓ ⊆ L) :
    H.bipartTerm L ℓ =
      (fun a b => H.bipartTerm L ℓ
        (a, fun v => ⟨0, by have := (H.siteDim_bounds v.1).1; omega⟩)
        (b, fun v => ⟨0, by have := (H.siteDim_bounds v.1).1; omega⟩)) ⊗ₖ
      (1 : Matrix (SubSpace H.siteDim Lᶜ) (SubSpace H.siteDim Lᶜ) ℂ) := by
  ext ⟨aL, aR⟩ ⟨bL, bR⟩
  simp only [bipartTerm, term, embedLocal, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, splitSpaceEquiv_apply, splitSpaceEquiv_symm_apply]
  by_cases hR : aR = bR
  · subst hR
    simp only [if_true, mul_one]
    have hiff : (∀ v : Fin n, v ∉ H.support ℓ →
        (if h : v ∈ L then aL ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) =
        (if h : v ∈ L then bL ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v))) ↔
        (∀ v : Fin n, v ∉ H.support ℓ →
        (if h : v ∈ L then aL ⟨v, h⟩ else ⟨0, by have := (H.siteDim_bounds v).1; omega⟩ : Fin (H.siteDim v)) =
        (if h : v ∈ L then bL ⟨v, h⟩ else ⟨0, by have := (H.siteDim_bounds v).1; omega⟩ : Fin (H.siteDim v))) := by
      constructor <;> intro hh v hv <;> have h1 := hh v hv <;> by_cases hvL : v ∈ L <;> simp [hvL] at h1 ⊢ <;> exact h1
    by_cases hc : ∀ v : Fin n, v ∉ H.support ℓ →
        (if h : v ∈ L then aL ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) =
        (if h : v ∈ L then bL ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v))
    · rw [if_pos hc, if_pos (hiff.mp hc)]
      congr 1 <;> (funext ⟨v, hv⟩; simp [hsub hv])
    · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
  · rw [if_neg hR, mul_zero]
    have hnot : ¬∀ v : Fin n, v ∉ H.support ℓ →
        (if h : v ∈ L then aL ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) =
        (if h : v ∈ L then bL ⟨v, h⟩ else bR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) := by
      intro hall; apply hR; funext ⟨v, hv⟩
      have hnv : v ∉ H.support ℓ := fun hm => (Finset.mem_compl.mp hv) (hsub hm)
      have := hall v hnv
      simpa [Finset.mem_compl.mp hv] using this
    exact if_neg hnot

lemma bipartTerm_eq_right_kron (L : Finset (Fin n)) {ℓ : Fin m} (hsub : H.support ℓ ⊆ Lᶜ) :
    H.bipartTerm L ℓ =
      (1 : Matrix (SubSpace H.siteDim L) (SubSpace H.siteDim L) ℂ) ⊗ₖ
      (fun a b => H.bipartTerm L ℓ
        (fun v => ⟨0, by have := (H.siteDim_bounds v.1).1; omega⟩, a)
        (fun v => ⟨0, by have := (H.siteDim_bounds v.1).1; omega⟩, b)) := by
  ext ⟨aL, aR⟩ ⟨bL, bR⟩
  simp only [bipartTerm, term, embedLocal, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, splitSpaceEquiv_apply, splitSpaceEquiv_symm_apply]
  by_cases hL : aL = bL
  · subst hL
    simp only [if_true, one_mul]
    have hiff : (∀ v : Fin n, v ∉ H.support ℓ →
        (if h : v ∈ L then aL ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) =
        (if h : v ∈ L then aL ⟨v, h⟩ else bR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v))) ↔
        (∀ v : Fin n, v ∉ H.support ℓ →
        (if h : v ∈ L then ⟨0, by have := (H.siteDim_bounds v).1; omega⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) =
        (if h : v ∈ L then ⟨0, by have := (H.siteDim_bounds v).1; omega⟩ else bR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v))) := by
      constructor <;> intro hh v hv <;> have h1 := hh v hv <;> by_cases hvL : v ∈ L <;> simp [hvL] at h1 ⊢ <;> exact h1
    by_cases hc : ∀ v : Fin n, v ∉ H.support ℓ →
        (if h : v ∈ L then aL ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) =
        (if h : v ∈ L then aL ⟨v, h⟩ else bR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v))
    · rw [if_pos hc, if_pos (hiff.mp hc)]
      congr 1 <;> (funext ⟨v, hv⟩; simp [Finset.mem_compl.mp (hsub hv)])
    · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
  · rw [if_neg hL, zero_mul]
    have hnot : ¬∀ v : Fin n, v ∉ H.support ℓ →
        (if h : v ∈ L then aL ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) =
        (if h : v ∈ L then bL ⟨v, h⟩ else bR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) := by
      intro hall; apply hL; funext ⟨v, hv⟩
      have hnv : v ∉ H.support ℓ := fun hm => (Finset.mem_compl.mp (hsub hm)) hv
      have := hall v hnv
      simpa [hv] using this
    exact if_neg hnot

/-- Canonical bipartition decomposition triple `(H_L, H_R, V) ∈ 𝒟(H; L | R)`. -/
noncomputable def canonicalDecomp (L : Finset (Fin n)) : DecompTriple (H.bipartOp L) where
  KL := H.internalLeftOp L
  KR := H.internalRightOp L
  W := H.crossingOp L
  hKL := by
    unfold internalLeftOp
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ext a b
    simp only [bipartTerm, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact congrArg (fun M : Matrix _ _ ℂ => M _ _) (H.term_isHermitian ℓ).eq
  hKR := by
    unfold internalRightOp
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ext a b
    simp only [bipartTerm, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact congrArg (fun M : Matrix _ _ ℂ => M _ _) (H.term_isHermitian ℓ).eq
  hW := H.crossingOp_isHermitian L
  eq_sum := by
    set sL := Finset.univ.filter (fun ℓ : Fin m => H.support ℓ ⊆ L)
    set sR := Finset.univ.filter (fun ℓ : Fin m => H.support ℓ ⊆ Lᶜ)
    set sC := H.crossingSet L
    have hdisjLR : Disjoint sL sR := by
      rw [Finset.disjoint_left]; intro ℓ hL hR
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (H.support_card ℓ).1
      exact (Finset.mem_compl.mp ((Finset.mem_filter.mp hR).2 hv)) ((Finset.mem_filter.mp hL).2 hv)
    have hdisjLC : Disjoint sL sC := by
      rw [Finset.disjoint_left]; intro ℓ hL hC
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hC).2.2
      exact (Finset.mem_compl.mp (Finset.mem_inter.mp hv).2) ((Finset.mem_filter.mp hL).2 (Finset.mem_inter.mp hv).1)
    have hdisjRC : Disjoint sR sC := by
      rw [Finset.disjoint_left]; intro ℓ hR hC
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hC).2.1
      exact (Finset.mem_compl.mp ((Finset.mem_filter.mp hR).2 (Finset.mem_inter.mp hv).1)) (Finset.mem_inter.mp hv).2
    have hunion : sL ∪ sR ∪ sC = Finset.univ := by
      ext ℓ; simp only [Finset.mem_union, Finset.mem_univ, iff_true, sL, sR, sC, crossingSet, Finset.mem_filter, true_and]
      by_cases h1 : (H.support ℓ ∩ L).Nonempty
      · by_cases h2 : (H.support ℓ ∩ Lᶜ).Nonempty
        · exact Or.inr ⟨h1, h2⟩
        · left; left; intro v hv; by_contra hnv
          exact h2 ⟨v, Finset.mem_inter.mpr ⟨hv, Finset.mem_compl.mpr hnv⟩⟩
      · left; right; intro v hv; refine Finset.mem_compl.mpr fun hvL => ?_
        exact h1 ⟨v, Finset.mem_inter.mpr ⟨hv, hvL⟩⟩
    have hKL_sum : H.internalLeftOp L ⊗ₖ (1 : Matrix (SubSpace H.siteDim Lᶜ) (SubSpace H.siteDim Lᶜ) ℂ) =
        ∑ ℓ ∈ sL, H.bipartTerm L ℓ := by
      unfold internalLeftOp
      have hlin : (∑ ℓ ∈ sL, fun a b => H.bipartTerm L ℓ
            (a, fun v => ⟨0, by have := (H.siteDim_bounds v.1).1; omega⟩)
            (b, fun v => ⟨0, by have := (H.siteDim_bounds v.1).1; omega⟩)) ⊗ₖ
          (1 : Matrix (SubSpace H.siteDim Lᶜ) (SubSpace H.siteDim Lᶜ) ℂ) =
          ∑ ℓ ∈ sL, (fun a b => H.bipartTerm L ℓ
            (a, fun v => ⟨0, by have := (H.siteDim_bounds v.1).1; omega⟩)
            (b, fun v => ⟨0, by have := (H.siteDim_bounds v.1).1; omega⟩)) ⊗ₖ
          (1 : Matrix (SubSpace H.siteDim Lᶜ) (SubSpace H.siteDim Lᶜ) ℂ) := by
        ext ⟨aL, aR⟩ ⟨bL, bR⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
      rw [hlin]
      exact Finset.sum_congr rfl fun ℓ hℓ => (H.bipartTerm_eq_left_kron L (Finset.mem_filter.mp hℓ).2).symm
    have hKR_sum : (1 : Matrix (SubSpace H.siteDim L) (SubSpace H.siteDim L) ℂ) ⊗ₖ H.internalRightOp L =
        ∑ ℓ ∈ sR, H.bipartTerm L ℓ := by
      unfold internalRightOp
      have hlin : (1 : Matrix (SubSpace H.siteDim L) (SubSpace H.siteDim L) ℂ) ⊗ₖ
          (∑ ℓ ∈ sR, fun a b => H.bipartTerm L ℓ
            (fun v => ⟨0, by have := (H.siteDim_bounds v.1).1; omega⟩, a)
            (fun v => ⟨0, by have := (H.siteDim_bounds v.1).1; omega⟩, b)) =
          ∑ ℓ ∈ sR, (1 : Matrix (SubSpace H.siteDim L) (SubSpace H.siteDim L) ℂ) ⊗ₖ
          (fun a b => H.bipartTerm L ℓ
            (fun v => ⟨0, by have := (H.siteDim_bounds v.1).1; omega⟩, a)
            (fun v => ⟨0, by have := (H.siteDim_bounds v.1).1; omega⟩, b)) := by
        ext ⟨aL, aR⟩ ⟨bL, bR⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
      rw [hlin]
      exact Finset.sum_congr rfl fun ℓ hℓ => (H.bipartTerm_eq_right_kron L (Finset.mem_filter.mp hℓ).2).symm
    unfold decoupledOp crossingOp bipartOp fullOp
    rw [hKL_sum, hKR_sum, ← Finset.sum_union hdisjLR,
      ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisjLC, hdisjRC⟩), hunion]
    ext p q; simp [bipartTerm, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply]

end LocalHamiltonian

/-! ### 2. Definition 1: Strength-Controlled Area Law -/

/-- **Definition 1** (`def:isit_area_law`): A finite Rényi order `α > 0` is strength-controlled
    if there exists `f_α : ℝ → ℝ → ℕ → ℕ → ℝ` (nonnegative for `β, λ ≥ 0`) bounding
    `S_α(Ψ_β; L L̄)` solely by `(β, λ_H(L), d, k)` across all `n, m, d, k, H, L, β`. -/
def IsStrengthControlled (α : ℝ) : Prop :=
  0 < α ∧ ∃ f : ℝ → ℝ → ℕ → ℕ → ℝ,
    (∀ β lam d k, 0 ≤ β → 0 ≤ lam → 2 ≤ d → 1 ≤ k → 0 ≤ f β lam d k) ∧
    ∀ (n m d k : ℕ) (H : LocalHamiltonian n m d k) (L : Finset (Fin n)) (β : ℝ),
      0 ≤ β →
      purifiedRenyi (H.bipartOp L) β α ≤ f β (H.crossingStrength L) d k

/-- **Definition 1** (`def:isit_area_law`) at `α = ∞`. -/
def IsStrengthControlledInf : Prop :=
  ∃ f : ℝ → ℝ → ℕ → ℕ → ℝ,
    (∀ β lam d k, 0 ≤ β → 0 ≤ lam → 2 ≤ d → 1 ≤ k → 0 ≤ f β lam d k) ∧
    ∀ (n m d k : ℕ) (H : LocalHamiltonian n m d k) (L : Finset (Fin n)) (β : ℝ),
      0 ≤ β →
      letI : Nonempty (SubSpace H.siteDim L) :=
        instNonemptySubSpace H.siteDim (fun v => (H.siteDim_bounds v).1) L
      letI : Nonempty (SubSpace H.siteDim Lᶜ) :=
        instNonemptySubSpace H.siteDim (fun v => (H.siteDim_bounds v).1) Lᶜ
      purifiedMinEntropy (H.bipartOp L) β ≤ f β (H.crossingStrength L) d k

/-! ### 3. Theorem 3: Crossing Projective-Norm Bound (`thm:isit_local`) -/

set_option maxHeartbeats 400000 in
/-- Matrix-unit tensor decomposition of any local bipartite operator supported on at most `r` sites
    on the left: `M` admits a `TensorDecomp` of length `≤ d^{2 r}` and `costInf ≤ d^{2 r} · ‖M‖_∞`. -/
lemma term_tensorDecomp_small_left {n m d k : ℕ} (H : LocalHamiltonian n m d k)
    (L : Finset (Fin n)) (ℓ : Fin m) :
    ∃ D : TensorDecomp (H.bipartTerm L ℓ),
      D.q ≤ d ^ (2 * (k / 2)) ∧
      (∑ u : Fin D.q, opNorm (D.A u) * opNorm (D.B u)) ≤
        (d : ℝ) ^ (2 * (k / 2)) * opNorm (H.bipartTerm L ℓ) := by
  have hcard : (H.support ℓ ∩ L).card + (H.support ℓ ∩ Lᶜ).card = (H.support ℓ).card := by
    have hdisj : Disjoint (H.support ℓ ∩ L) (H.support ℓ ∩ Lᶜ) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext v; simp; tauto
  have hle_k := (H.support_card ℓ).2
  have hmin : (H.support ℓ ∩ L).card ≤ k / 2 ∨ (H.support ℓ ∩ Lᶜ).card ≤ k / 2 := by omega
  rcases hmin with hL | hR
  · -- Small left support: `|X_ℓ ∩ L| ≤ ⌊k/2⌋`.
    set SL := H.support ℓ ∩ L
    let eL := Fintype.equivFin (SubSpace H.siteDim SL × SubSpace H.siteDim SL)
    let splitL : SubSpace H.siteDim L ≃ SubSpace H.siteDim SL × SubSpace H.siteDim (L \ SL) :=
      { toFun := fun f => (fun v => f ⟨v.1, (Finset.mem_inter.mp v.2).2⟩,
                           fun v => f ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩)
        invFun := fun p v => if h : v.1 ∈ SL then p.1 ⟨v.1, h⟩
          else p.2 ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, h⟩⟩
        left_inv := fun f => by funext ⟨v, hv⟩; by_cases h : v ∈ SL <;> simp [h]
        right_inv := fun p => by
          apply Prod.ext
          · funext ⟨v, hv⟩; simp [hv]
          · funext ⟨v, hv⟩; simp [(Finset.mem_sdiff.mp hv).2] }
    let q := Fintype.card (SubSpace H.siteDim SL × SubSpace H.siteDim SL)
    let A : Fin q → Matrix (SubSpace H.siteDim L) (SubSpace H.siteDim L) ℂ := fun u =>
      Matrix.reindex splitL.symm splitL.symm
        (unitMatrix (eL.symm u).1 (eL.symm u).2 ⊗ₖ
          (1 : Matrix (SubSpace H.siteDim (L \ SL)) (SubSpace H.siteDim (L \ SL)) ℂ))
    obtain ⟨l0⟩ := instNonemptySubSpace H.siteDim (fun v => (H.siteDim_bounds v).1) (L \ SL)
    let B : Fin q → Matrix (SubSpace H.siteDim Lᶜ) (SubSpace H.siteDim Lᶜ) ℂ := fun u =>
      fun r s => H.bipartTerm L ℓ (splitL.symm ((eL.symm u).1, l0), r)
        (splitL.symm ((eL.symm u).2, l0), s)
    have hD_eq : H.bipartTerm L ℓ = ∑ u : Fin q, A u ⊗ₖ B u := by
      ext ⟨aL, aR⟩ ⟨bL, bR⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
      rw [Finset.sum_eq_single (eL ((splitL aL).1, (splitL bL).1))]
      · simp only [Equiv.symm_apply_apply, A, B, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm, Matrix.kroneckerMap_apply, unitMatrix, Matrix.one_apply,
          and_self, if_true, one_mul]
        by_cases hrest : (splitL aL).2 = (splitL bL).2
        · rw [if_pos hrest, one_mul]
          simp only [LocalHamiltonian.bipartTerm, LocalHamiltonian.term, embedLocal,
            Matrix.reindex_apply, Matrix.submatrix_apply, splitSpaceEquiv_apply, splitSpaceEquiv_symm_apply]
          have hiff : (∀ v : Fin n, v ∉ H.support ℓ →
              (if h : v ∈ L then aL ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) =
              (if h : v ∈ L then bL ⟨v, h⟩ else bR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v))) ↔
              (∀ v : Fin n, v ∉ H.support ℓ →
              (if h : v ∈ L then (splitL.symm ((splitL aL).1, l0)) ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) =
              (if h : v ∈ L then (splitL.symm ((splitL bL).1, l0)) ⟨v, h⟩ else bR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v))) := by
            constructor <;> intro hh v hv <;> have h1 := hh v hv <;> by_cases hvL : v ∈ L
            · have hnS : v ∉ SL := fun hm => hv (Finset.mem_inter.mp hm).1
              simp [hvL, splitL, hnS]
            · simpa [hvL] using h1
            · have hnS : v ∉ SL := fun hm => hv (Finset.mem_inter.mp hm).1
              have hreq := congrFun hrest ⟨v, Finset.mem_sdiff.mpr ⟨hvL, hnS⟩⟩
              simpa [hvL, splitL] using hreq
            · simpa [hvL] using h1
          by_cases hc : ∀ v : Fin n, v ∉ H.support ℓ →
              (if h : v ∈ L then aL ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) =
              (if h : v ∈ L then bL ⟨v, h⟩ else bR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v))
          · rw [if_pos hc, if_pos (hiff.mp hc)]
            congr 1 <;> funext ⟨v, hv⟩
            · by_cases hvL : v ∈ L
              · simp [hvL, splitL, Finset.mem_inter.mpr ⟨hv, hvL⟩]
              · simp [hvL]
            · by_cases hvL : v ∈ L
              · simp [hvL, splitL, Finset.mem_inter.mpr ⟨hv, hvL⟩]
              · simp [hvL]
          · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
        · rw [if_neg hrest, zero_mul]
          simp only [LocalHamiltonian.bipartTerm, LocalHamiltonian.term, embedLocal,
            Matrix.reindex_apply, Matrix.submatrix_apply, splitSpaceEquiv_apply, splitSpaceEquiv_symm_apply]
          have hnot : ¬∀ v : Fin n, v ∉ H.support ℓ →
              (if h : v ∈ L then aL ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) =
              (if h : v ∈ L then bL ⟨v, h⟩ else bR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) := by
            intro hall; apply hrest; funext ⟨v, hv⟩
            have hvL := (Finset.mem_sdiff.mp hv).1
            have hnv : v ∉ H.support ℓ := fun hm => (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mpr ⟨hm, hvL⟩)
            have := hall v hnv
            simpa [hvL, splitL] using this
          exact if_neg hnot
      · intro u _ hu
        have hne : eL.symm u ≠ ((splitL aL).1, (splitL bL).1) := fun h => hu (by rw [← h, Equiv.apply_symm_apply])
        have hpair : ¬((splitL aL).1 = (eL.symm u).1 ∧ (splitL bL).1 = (eL.symm u).2) := fun h => hne (Prod.ext h.1.symm h.2.symm)
        simp [A, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, unitMatrix, hpair]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    refine ⟨⟨q, A, B, hD_eq⟩, ?_, ?_⟩
    · have hc := card_subSpace_le H.siteDim (fun v => (H.siteDim_bounds v).2) SL
      have hdSL : Fintype.card (SubSpace H.siteDim SL) ≤ d ^ (k / 2) :=
        hc.trans (Nat.pow_le_pow_right (by have := H.hd; omega) hL)
      change Fintype.card (SubSpace H.siteDim SL × SubSpace H.siteDim SL) ≤ d ^ (2 * (k / 2))
      rw [Fintype.card_prod, two_mul, pow_add]
      exact Nat.mul_le_mul hdSL hdSL
    · have hA_le : ∀ u, opNorm (A u) ≤ 1 := fun u => by
        simp only [A, opNorm_reindex]
        exact (opNorm_kronecker_le _ _).trans (by
          nlinarith [opNorm_unitMatrix_le (eL.symm u).1 (eL.symm u).2,
            opNorm_one_le (m := SubSpace H.siteDim (L \ SL)),
            opNorm_nonneg (unitMatrix (eL.symm u).1 (eL.symm u).2)])
      have hB_le : ∀ u, opNorm (B u) ≤ opNorm (H.bipartTerm L ℓ) := fun u => by
        refine opNorm_le_of_mulVec (B u) (opNorm_nonneg (H.bipartTerm L ℓ)) fun x => ?_
        let aL2 : SubSpace H.siteDim L := splitL.symm ((eL.symm u).2, l0)
        let aL1 : SubSpace H.siteDim L := splitL.symm ((eL.symm u).1, l0)
        let y : EuclideanSpace ℂ (SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ) :=
          WithLp.equiv 2 _ |>.symm (fun p => if p.1 = aL2 then x p.2 else 0)
        have hy : ‖y‖ = ‖x‖ := by
          have : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [euclidean_norm_sq, euclidean_norm_sq, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single aL2 (fun a _ ha => by simp [y, ha])
              (fun h => absurd (Finset.mem_univ _) h)]
            simp [y]
          nlinarith [norm_nonneg y, norm_nonneg x]
        have hle : ‖Matrix.toEuclideanLin (B u) x‖ ≤ ‖Matrix.toEuclideanLin (H.bipartTerm L ℓ) y‖ := by
          have hsq : ‖Matrix.toEuclideanLin (B u) x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (H.bipartTerm L ℓ) y‖ ^ 2 := by
            rw [euclidean_norm_sq, euclidean_norm_sq, Fintype.sum_prod_type]
            refine le_trans ?_ (Finset.single_le_sum
              (fun a _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ aL1))
            refine le_of_eq (Finset.sum_congr rfl fun r _ => ?_)
            congr 1
            simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
              WithLp.equiv_symm_pi_apply, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single aL2 (fun a _ ha => by simp [y, ha])
              (fun h => absurd (Finset.mem_univ _) h)]
            refine Finset.sum_congr rfl fun s _ => ?_
            have hy_s : (WithLp.equiv 2 (SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ → ℂ)) y (aL2, s) =
                (WithLp.equiv 2 (SubSpace H.siteDim Lᶜ → ℂ)) x s := by
              change (if aL2 = aL2 then x s else 0) = x s; simp
            rw [hy_s]
          nlinarith [norm_nonneg (Matrix.toEuclideanLin (B u) x),
            norm_nonneg (Matrix.toEuclideanLin (H.bipartTerm L ℓ) y)]
        rw [← hy]; exact hle.trans (opNorm_mulVec_le (H.bipartTerm L ℓ) y)
      calc ∑ u : Fin q, opNorm (A u) * opNorm (B u)
          ≤ ∑ _u : Fin q, 1 * opNorm (H.bipartTerm L ℓ) :=
              Finset.sum_le_sum fun u _ => mul_le_mul (hA_le u) (hB_le u) (opNorm_nonneg _) zero_le_one
        _ = (q : ℝ) * opNorm (H.bipartTerm L ℓ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) ^ (2 * (k / 2)) * opNorm (H.bipartTerm L ℓ) := by
              apply mul_le_mul_of_nonneg_right _ (opNorm_nonneg _)
              have hc := card_subSpace_le H.siteDim (fun v => (H.siteDim_bounds v).2) SL
              have hdSL : Fintype.card (SubSpace H.siteDim SL) ≤ d ^ (k / 2) :=
                hc.trans (Nat.pow_le_pow_right (by have := H.hd; omega) hL)
              have hq_nat : q ≤ d ^ (2 * (k / 2)) := by
                change Fintype.card (SubSpace H.siteDim SL × SubSpace H.siteDim SL) ≤ d ^ (2 * (k / 2))
                rw [Fintype.card_prod, two_mul, pow_add]; exact Nat.mul_le_mul hdSL hdSL
              exact_mod_cast hq_nat
  · -- Symmetric small right support: `|X_ℓ ∩ Lᶜ| ≤ ⌊k/2⌋`.
    set SR := H.support ℓ ∩ Lᶜ
    let eR := Fintype.equivFin (SubSpace H.siteDim SR × SubSpace H.siteDim SR)
    let splitR : SubSpace H.siteDim Lᶜ ≃ SubSpace H.siteDim SR × SubSpace H.siteDim (Lᶜ \ SR) :=
      { toFun := fun f => (fun v => f ⟨v.1, (Finset.mem_inter.mp v.2).2⟩,
                           fun v => f ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩)
        invFun := fun p v => if h : v.1 ∈ SR then p.1 ⟨v.1, h⟩
          else p.2 ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, h⟩⟩
        left_inv := fun f => by funext ⟨v, hv⟩; by_cases h : v ∈ SR <;> simp [h]
        right_inv := fun p => by
          apply Prod.ext
          · funext ⟨v, hv⟩; simp [hv]
          · funext ⟨v, hv⟩; simp [(Finset.mem_sdiff.mp hv).2] }
    let q := Fintype.card (SubSpace H.siteDim SR × SubSpace H.siteDim SR)
    let B : Fin q → Matrix (SubSpace H.siteDim Lᶜ) (SubSpace H.siteDim Lᶜ) ℂ := fun u =>
      Matrix.reindex splitR.symm splitR.symm
        (unitMatrix (eR.symm u).1 (eR.symm u).2 ⊗ₖ
          (1 : Matrix (SubSpace H.siteDim (Lᶜ \ SR)) (SubSpace H.siteDim (Lᶜ \ SR)) ℂ))
    obtain ⟨r0⟩ := instNonemptySubSpace H.siteDim (fun v => (H.siteDim_bounds v).1) (Lᶜ \ SR)
    let A : Fin q → Matrix (SubSpace H.siteDim L) (SubSpace H.siteDim L) ℂ := fun u =>
      fun r s => H.bipartTerm L ℓ (r, splitR.symm ((eR.symm u).1, r0))
        (s, splitR.symm ((eR.symm u).2, r0))
    have hD_eq : H.bipartTerm L ℓ = ∑ u : Fin q, A u ⊗ₖ B u := by
      ext ⟨aL, aR⟩ ⟨bL, bR⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
      rw [Finset.sum_eq_single (eR ((splitR aR).1, (splitR bR).1))]
      · simp only [Equiv.symm_apply_apply, A, B, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm, Matrix.kroneckerMap_apply, unitMatrix, Matrix.one_apply,
          and_self, if_true, one_mul]
        by_cases hrest : (splitR aR).2 = (splitR bR).2
        · rw [if_pos hrest, mul_one]
          simp only [LocalHamiltonian.bipartTerm, LocalHamiltonian.term, embedLocal,
            Matrix.reindex_apply, Matrix.submatrix_apply, splitSpaceEquiv_apply, splitSpaceEquiv_symm_apply]
          have hiff : (∀ v : Fin n, v ∉ H.support ℓ →
              (if h : v ∈ L then aL ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) =
              (if h : v ∈ L then bL ⟨v, h⟩ else bR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v))) ↔
              (∀ v : Fin n, v ∉ H.support ℓ →
              (if h : v ∈ L then aL ⟨v, h⟩ else (splitR.symm ((splitR aR).1, r0)) ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) =
              (if h : v ∈ L then bL ⟨v, h⟩ else (splitR.symm ((splitR bR).1, r0)) ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v))) := by
            constructor <;> intro hh v hv <;> have h1 := hh v hv <;> by_cases hvL : v ∈ L
            · simpa [hvL] using h1
            · have hnS : v ∉ SR := fun hm => hv (Finset.mem_inter.mp hm).1
              simp [hvL, splitR, hnS]
            · simpa [hvL] using h1
            · have hnS : v ∉ SR := fun hm => hv (Finset.mem_inter.mp hm).1
              have hreq := congrFun hrest ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hvL, hnS⟩⟩
              simpa [hvL, splitR] using hreq
          by_cases hc : ∀ v : Fin n, v ∉ H.support ℓ →
              (if h : v ∈ L then aL ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) =
              (if h : v ∈ L then bL ⟨v, h⟩ else bR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v))
          · rw [if_pos hc, if_pos (hiff.mp hc)]
            congr 1 <;> funext ⟨v, hv⟩
            · by_cases hvL : v ∈ L
              · simp [hvL]
              · simp [hvL, splitR, Finset.mem_inter.mpr ⟨hv, Finset.mem_compl.mpr hvL⟩]
            · by_cases hvL : v ∈ L
              · simp [hvL]
              · simp [hvL, splitR, Finset.mem_inter.mpr ⟨hv, Finset.mem_compl.mpr hvL⟩]
          · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
        · rw [if_neg hrest, mul_zero]
          simp only [LocalHamiltonian.bipartTerm, LocalHamiltonian.term, embedLocal,
            Matrix.reindex_apply, Matrix.submatrix_apply, splitSpaceEquiv_apply, splitSpaceEquiv_symm_apply]
          have hnot : ¬∀ v : Fin n, v ∉ H.support ℓ →
              (if h : v ∈ L then aL ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) =
              (if h : v ∈ L then bL ⟨v, h⟩ else bR ⟨v, Finset.mem_compl.mpr h⟩ : Fin (H.siteDim v)) := by
            intro hall; apply hrest; funext ⟨v, hv⟩
            have hvC := (Finset.mem_sdiff.mp hv).1
            have hvL := Finset.mem_compl.mp hvC
            have hnv : v ∉ H.support ℓ := fun hm => (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mpr ⟨hm, hvC⟩)
            have := hall v hnv
            simpa [hvL, splitR] using this
          exact if_neg hnot
      · intro u _ hu
        have hne : eR.symm u ≠ ((splitR aR).1, (splitR bR).1) := fun h => hu (by rw [← h, Equiv.apply_symm_apply])
        have hpair : ¬((splitR aR).1 = (eR.symm u).1 ∧ (splitR bR).1 = (eR.symm u).2) := fun h => hne (Prod.ext h.1.symm h.2.symm)
        simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.kroneckerMap_apply, unitMatrix, hpair, if_false, zero_mul, mul_zero]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    refine ⟨⟨q, A, B, hD_eq⟩, ?_, ?_⟩
    · have hc := card_subSpace_le H.siteDim (fun v => (H.siteDim_bounds v).2) SR
      have hdSR : Fintype.card (SubSpace H.siteDim SR) ≤ d ^ (k / 2) :=
        hc.trans (Nat.pow_le_pow_right (by have := H.hd; omega) hR)
      change Fintype.card (SubSpace H.siteDim SR × SubSpace H.siteDim SR) ≤ d ^ (2 * (k / 2))
      rw [Fintype.card_prod, two_mul, pow_add]; exact Nat.mul_le_mul hdSR hdSR
    · have hB_le : ∀ u, opNorm (B u) ≤ 1 := fun u => by
        rw [show B u = Matrix.reindex splitR.symm splitR.symm
          (unitMatrix (eR.symm u).1 (eR.symm u).2 ⊗ₖ
            (1 : Matrix (SubSpace H.siteDim (Lᶜ \ SR)) (SubSpace H.siteDim (Lᶜ \ SR)) ℂ)) from rfl,
          opNorm_reindex]
        have h1 := opNorm_unitMatrix_le (eR.symm u).1 (eR.symm u).2
        have h2 := opNorm_one_le (m := SubSpace H.siteDim (Lᶜ \ SR))
        have h0 := opNorm_nonneg (unitMatrix (eR.symm u).1 (eR.symm u).2)
        exact (opNorm_kronecker_le _ _).trans (mul_le_one₀ h1 (opNorm_nonneg _) h2)
      have hA_le : ∀ u, opNorm (A u) ≤ opNorm (H.bipartTerm L ℓ) := fun u => by
        refine opNorm_le_of_mulVec (A u) (opNorm_nonneg (H.bipartTerm L ℓ)) fun x => ?_
        let aR2 : SubSpace H.siteDim Lᶜ := splitR.symm ((eR.symm u).2, r0)
        let aR1 : SubSpace H.siteDim Lᶜ := splitR.symm ((eR.symm u).1, r0)
        let y : EuclideanSpace ℂ (SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ) :=
          WithLp.equiv 2 _ |>.symm (fun p => if p.2 = aR2 then x p.1 else 0)
        have hy : ‖y‖ = ‖x‖ := by
          have : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [euclidean_norm_sq, euclidean_norm_sq, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single aR2 (fun b _ hb => by simp [y, hb])
              (fun h => absurd (Finset.mem_univ _) h)]
            simp [y]
          nlinarith [norm_nonneg y, norm_nonneg x]
        have hle : ‖Matrix.toEuclideanLin (A u) x‖ ≤ ‖Matrix.toEuclideanLin (H.bipartTerm L ℓ) y‖ := by
          have hsq : ‖Matrix.toEuclideanLin (A u) x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (H.bipartTerm L ℓ) y‖ ^ 2 := by
            rw [euclidean_norm_sq, euclidean_norm_sq, Fintype.sum_prod_type]
            refine Finset.sum_le_sum fun a _ => ?_
            refine le_trans ?_ (Finset.single_le_sum
              (fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ aR1))
            refine le_of_eq ?_
            congr 1
            simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
              WithLp.equiv_symm_pi_apply, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_eq_single aR2 (fun b _ hb => by simp [y, hb])
              (fun h => absurd (Finset.mem_univ _) h)]
            have hy_s : (WithLp.equiv 2 (SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ → ℂ)) y (s, aR2) =
                (WithLp.equiv 2 (SubSpace H.siteDim L → ℂ)) x s := by
              change (if aR2 = aR2 then x s else 0) = x s; simp
            rw [hy_s]
          nlinarith [norm_nonneg (Matrix.toEuclideanLin (A u) x),
            norm_nonneg (Matrix.toEuclideanLin (H.bipartTerm L ℓ) y)]
        rw [← hy]; exact hle.trans (opNorm_mulVec_le (H.bipartTerm L ℓ) y)
      calc ∑ u : Fin q, opNorm (A u) * opNorm (B u)
          ≤ ∑ _u : Fin q, opNorm (H.bipartTerm L ℓ) * 1 :=
              Finset.sum_le_sum fun u _ => mul_le_mul (hA_le u) (hB_le u) (opNorm_nonneg _) (opNorm_nonneg _)
        _ = (q : ℝ) * opNorm (H.bipartTerm L ℓ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) ^ (2 * (k / 2)) * opNorm (H.bipartTerm L ℓ) := by
              apply mul_le_mul_of_nonneg_right _ (opNorm_nonneg _)
              have hc := card_subSpace_le H.siteDim (fun v => (H.siteDim_bounds v).2) SR
              have hdSR : Fintype.card (SubSpace H.siteDim SR) ≤ d ^ (k / 2) :=
                hc.trans (Nat.pow_le_pow_right (by have := H.hd; omega) hR)
              have hq_nat : q ≤ d ^ (2 * (k / 2)) := by
                change Fintype.card (SubSpace H.siteDim SR × SubSpace H.siteDim SR) ≤ d ^ (2 * (k / 2))
                rw [Fintype.card_prod, two_mul, pow_add]; exact Nat.mul_le_mul hdSR hdSR
              exact_mod_cast hq_nat

/-- **Theorem 3** (`thm:isit_local`, `thm_local`):
    `‖V‖_{π,∞} ≤ d^{2 · ⌊k / 2⌋} · λ_H(L)`. -/
theorem thm_local {n m d k : ℕ} (H : LocalHamiltonian n m d k) (L : Finset (Fin n)) :
    projCrossNormInf (H.crossingOp L) ≤ (d : ℝ) ^ (2 * (k / 2)) * H.crossingStrength L := by
  unfold LocalHamiltonian.crossingOp LocalHamiltonian.crossingStrength
  refine (projCrossNormInf_sum_le (H.crossingSet L) (fun ℓ => H.bipartTerm L ℓ)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  obtain ⟨D, _, hcost⟩ := term_tensorDecomp_small_left H L ℓ
  exact (projCrossNormInf_le_decomp D).trans hcost

/-! ### 4. Corollary 2: Closed-Form Area Laws (`cor:isit_area`) -/

/-- **Corollary 2** (`cor:isit_area`, `cor_area`):
    Topology-independent area laws for all `k`-local Hamiltonians. -/
theorem cor_area {n m d k : ℕ} (H : LocalHamiltonian n m d k) (L : Finset (Fin n))
    {β : ℝ} (hβ : 0 ≤ β) :
    (∀ α : ℝ, 1 / 2 ≤ α →
      purifiedRenyi (H.bipartOp L) β α ≤
        β * ((d : ℝ) ^ (2 * (k / 2)) + 1) * H.crossingStrength L) ∧
    (∀ α : ℝ, 1 < α →
      purifiedRenyi (H.bipartOp L) β α ≤
        (α * β / (α - 1)) * H.crossingStrength L) ∧
    (letI : Nonempty (SubSpace H.siteDim L) :=
       instNonemptySubSpace H.siteDim (fun v => (H.siteDim_bounds v).1) L
     letI : Nonempty (SubSpace H.siteDim Lᶜ) :=
       instNonemptySubSpace H.siteDim (fun v => (H.siteDim_bounds v).1) Lᶜ
     purifiedMinEntropy (H.bipartOp L) β ≤ β * H.crossingStrength L) := by
  haveI : Nonempty (SubSpace H.siteDim L) := instNonemptySubSpace H.siteDim (fun v => (H.siteDim_bounds v).1) L
  haveI : Nonempty (SubSpace H.siteDim Lᶜ) := instNonemptySubSpace H.siteDim (fun v => (H.siteDim_bounds v).1) Lᶜ
  let T := H.canonicalDecomp L
  have hpi := thm_local H L
  have hop : opNorm T.W ≤ H.crossingStrength L := H.opNorm_crossingOp_le L
  have hdl : deltaLambda (H.bipartOp L) ≤ 2 * H.crossingStrength L :=
    (deltaLambda_le_triple T).trans ((spectralWidth_le_two_opNorm T.hW).trans (by linarith))
  refine ⟨fun α hα => ?_, fun α hα => ?_, ?_⟩
  · have hc := cor_var (H.bipartOp_isHermitian L) hβ hα T
    calc purifiedRenyi (H.bipartOp L) β α
        ≤ β * (projCrossNormInf (H.crossingOp L) + opNorm (H.crossingOp L)) :=
            hc.1.trans (hc.2.1.trans hc.2.2)
      _ ≤ β * ((d : ℝ) ^ (2 * (k / 2)) * H.crossingStrength L + H.crossingStrength L) :=
            mul_le_mul_of_nonneg_left (add_le_add hpi hop) hβ
      _ = β * ((d : ℝ) ^ (2 * (k / 2)) + 1) * H.crossingStrength L := by ring
  · have hs := thm_spectral (H.bipartOp_isHermitian L) hβ hα
    have hcoeff : 0 ≤ α * β / (2 * (α - 1)) := by
      have : 0 < α - 1 := by linarith
      positivity
    calc purifiedRenyi (H.bipartOp L) β α
        ≤ (α * β / (2 * (α - 1))) * deltaLambda (H.bipartOp L) := hs
      _ ≤ (α * β / (2 * (α - 1))) * (2 * H.crossingStrength L) :=
            mul_le_mul_of_nonneg_left hdl hcoeff
      _ = (α * β / (α - 1)) * H.crossingStrength L := by
            field_simp [show α - 1 ≠ 0 by linarith]; ring
  · have hs := thm_spectral_inf (H.bipartOp_isHermitian L) hβ
    calc purifiedMinEntropy (H.bipartOp L) β
        ≤ (β / 2) * deltaLambda (H.bipartOp L) := hs
      _ ≤ (β / 2) * (2 * H.crossingStrength L) := mul_le_mul_of_nonneg_left hdl (by linarith)
      _ = β * H.crossingStrength L := by ring

/-! ### 5. Example 1: 1D Transverse-Field Ising Model (`ex:isit_chain`) -/

def tfimSupport (n : ℕ) (ℓ : Fin (2 * n - 1)) : Finset (Fin n) :=
  if h : ℓ.1 < n - 1 then {⟨ℓ.1, by omega⟩, ⟨ℓ.1 + 1, by omega⟩}
  else {⟨ℓ.1 - (n - 1), by omega⟩}

noncomputable def tfimLocalTerm (n : ℕ) (J g : ℝ) (ℓ : Fin (2 * n - 1)) :
    Matrix (SubSpace (fun _ => 2) (tfimSupport n ℓ))
      (SubSpace (fun _ => 2) (tfimSupport n ℓ)) ℂ :=
  if h : ℓ.1 < n - 1 then
    let hm1 : (⟨ℓ.1, by omega⟩ : Fin n) ∈ tfimSupport n ℓ := by
      simp [tfimSupport, h]
    let hm2 : (⟨ℓ.1 + 1, by omega⟩ : Fin n) ∈ tfimSupport n ℓ := by
      simp [tfimSupport, h]
    ((-J : ℝ) : ℂ) • Matrix.of (fun a b : SubSpace (fun _ => 2) (tfimSupport n ℓ) =>
      pauliZ (a ⟨⟨ℓ.1, by omega⟩, hm1⟩) (b ⟨⟨ℓ.1, by omega⟩, hm1⟩) *
      pauliZ (a ⟨⟨ℓ.1 + 1, by omega⟩, hm2⟩) (b ⟨⟨ℓ.1 + 1, by omega⟩, hm2⟩))
  else
    let hm : (⟨ℓ.1 - (n - 1), by omega⟩ : Fin n) ∈ tfimSupport n ℓ := by
      simp [tfimSupport, h]
    ((-g : ℝ) : ℂ) • Matrix.of (fun a b : SubSpace (fun _ => 2) (tfimSupport n ℓ) =>
      pauliX (a ⟨⟨ℓ.1 - (n - 1), by omega⟩, hm⟩) (b ⟨⟨ℓ.1 - (n - 1), by omega⟩, hm⟩))

/-- **Example 1** (`ex:isit_chain`): The 1D transverse-field Ising model on `n ≥ 2` qubits
    with couplings `J, g > 0`, split at `r ∈ {1, ..., n - 1}`, has crossing term `-J · Z_r Z_{r+1}`
    with `λ_H(L) = J` and `‖V‖_{π,∞} = ‖V‖_∞ = J`. -/
noncomputable def tfim (n : ℕ) (hn : 2 ≤ n) (J g : ℝ) : LocalHamiltonian n (2 * n - 1) 2 2 where
  hn := by omega
  hm := by omega
  hd := le_rfl
  hk := ⟨by omega, hn⟩
  siteDim := fun _ => 2
  siteDim_bounds := fun _ => ⟨le_rfl, le_rfl⟩
  support := tfimSupport n
  support_card := fun ℓ => by
    unfold tfimSupport
    by_cases h : ℓ.1 < n - 1
    · rw [dif_pos h]
      have hne : (⟨ℓ.1, by omega⟩ : Fin n) ≠ ⟨ℓ.1 + 1, by omega⟩ := by
        intro he; have := congrArg Fin.val he; dsimp only at this; omega
      rw [Finset.card_pair hne]; omega
    · rw [dif_neg h]; simp
  localTerm := tfimLocalTerm n J g
  localTerm_herm := fun ℓ => by
    unfold tfimLocalTerm
    by_cases h : ℓ.1 < n - 1
    · rw [dif_pos h]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
      ext a b
      simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, smul_eq_mul, StarMul.star_mul]
      congr 1
      have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ =>
        M (a ⟨⟨ℓ.1, by omega⟩, by simp [tfimSupport, h]⟩)
          (b ⟨⟨ℓ.1, by omega⟩, by simp [tfimSupport, h]⟩)) pauliZ_isHermitian.eq
      have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ =>
        M (a ⟨⟨ℓ.1 + 1, by omega⟩, by simp [tfimSupport, h]⟩)
          (b ⟨⟨ℓ.1 + 1, by omega⟩, by simp [tfimSupport, h]⟩)) pauliZ_isHermitian.eq
      simp only [Matrix.conjTranspose_apply] at h1 h2
      rw [h1, h2, mul_comm]
    · rw [dif_neg h]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
      ext a b
      simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, smul_eq_mul]
      congr 1
      exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ =>
        M (a ⟨⟨ℓ.1 - (n - 1), by omega⟩, by simp [tfimSupport, h]⟩)
          (b ⟨⟨ℓ.1 - (n - 1), by omega⟩, by simp [tfimSupport, h]⟩)) pauliX_isHermitian.eq

private lemma tfim_crossing_localTerm_opNorm (n : ℕ) (hn : 2 ≤ n) (r : ℕ)
    (hr : 1 ≤ r ∧ r ≤ n - 1) {J : ℝ} (hJ : 0 < J) (g : ℝ) :
    opNorm ((tfim n hn J g).localTerm ⟨r - 1, by omega⟩) = J := by
  simp only [tfim, tfimLocalTerm, dif_pos (show r - 1 < n - 1 by omega)]
  rw [opNorm_real_smul, abs_neg, abs_of_pos hJ]
  set s : Finset (Fin n) := tfimSupport n ⟨r - 1, by omega⟩
  have hs_def : s = {⟨r - 1, by omega⟩, ⟨r - 1 + 1, by omega⟩} := by
    simp only [s, tfimSupport, dif_pos (show r - 1 < n - 1 by omega)]
  let idx1 : s := ⟨⟨r - 1, by omega⟩, by simp [hs_def]⟩
  let idx2 : s := ⟨⟨r - 1 + 1, by omega⟩, by simp [hs_def]⟩
  let Z2 : Matrix (SubSpace (fun _ => 2) s) (SubSpace (fun _ => 2) s) ℂ :=
    Matrix.of fun a b => pauliZ (a idx1) (b idx1) * pauliZ (a idx2) (b idx2)
  have hZ2_eq : Z2 = fun a b => if a = b then
      (if a idx1 = 0 then 1 else -1) * (if a idx2 = 0 then 1 else -1) else 0 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Z2, Matrix.of_apply, if_true]
      have hz : ∀ x : Fin 2, pauliZ x x = if x = 0 then (1 : ℂ) else -1 := fun x => by
        fin_cases x <;> simp [pauliZ]
      rw [hz (a idx1), hz (a idx2)]
    · simp only [if_neg hab]
      have hne : a idx1 ≠ b idx1 ∨ a idx2 ≠ b idx2 := by
        by_contra hh; push_neg at hh; apply hab; funext ⟨v, hv⟩
        simp only [hs_def, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hh.1
        · exact hh.2
      have hzo : ∀ x y : Fin 2, x ≠ y → pauliZ x y = 0 := fun x y hxy => by
        fin_cases x <;> fin_cases y <;> simp [pauliZ] at hxy ⊢
      rcases hne with h1 | h2
      · simp only [Z2, Matrix.of_apply, hzo _ _ h1, zero_mul]
      · simp only [Z2, Matrix.of_apply, hzo _ _ h2, mul_zero]
  have hle : opNorm Z2 ≤ 1 := opNorm_le_of_mulVec Z2 zero_le_one fun x => by
    rw [one_mul]
    have hsq : ‖Matrix.toEuclideanLin Z2 x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [euclidean_norm_sq, euclidean_norm_sq]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hmv : Matrix.toEuclideanLin Z2 x a =
          (if a idx1 = 0 then (1 : ℂ) else -1) * (if a idx2 = 0 then (1 : ℂ) else -1) * x a := by
        simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, hZ2_eq]
      rw [hmv]
      by_cases h1 : a idx1 = 0 <;> by_cases h2 : a idx2 = 0 <;> simp [h1, h2]
    nlinarith [norm_nonneg (Matrix.toEuclideanLin Z2 x), norm_nonneg x]
  have hge : 1 ≤ opNorm Z2 := by
    let a0 : SubSpace (fun _ => 2) s := fun _ => 0
    let e0 : EuclideanSpace ℂ (SubSpace (fun _ => 2) s) :=
      WithLp.equiv 2 _ |>.symm (fun a => if a = a0 then 1 else 0)
    have h1 : ‖e0‖ = 1 := by
      have : ‖e0‖ ^ 2 = 1 := by
        rw [euclidean_norm_sq, Finset.sum_eq_single a0] <;> simp [e0]
      nlinarith [norm_nonneg e0]
    have h2 : ‖Matrix.toEuclideanLin Z2 e0‖ = 1 := by
      have : ‖Matrix.toEuclideanLin Z2 e0‖ ^ 2 = 1 := by
        rw [euclidean_norm_sq, Finset.sum_eq_single a0]
        · simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, hZ2_eq, e0, a0]
        · intro a _ ha
          simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, hZ2_eq, e0, ha]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      nlinarith [norm_nonneg (Matrix.toEuclideanLin Z2 e0)]
    have hm := opNorm_mulVec_le Z2 e0
    rw [h1, h2, mul_one] at hm; exact hm
  have hZ2_norm : opNorm Z2 = 1 := le_antisymm hle hge
  have hZ2_eq_m : (Matrix.of fun a b : SubSpace (fun _ => 2) s =>
      pauliZ (a ⟨⟨r - 1, by omega⟩, by simp [s, tfimSupport, show r - 1 < n - 1 by omega]⟩)
             (b ⟨⟨r - 1, by omega⟩, by simp [s, tfimSupport, show r - 1 < n - 1 by omega]⟩) *
      pauliZ (a ⟨⟨r - 1 + 1, by omega⟩, by simp [s, tfimSupport, show r - 1 < n - 1 by omega]⟩)
             (b ⟨⟨r - 1 + 1, by omega⟩, by simp [s, tfimSupport, show r - 1 < n - 1 by omega]⟩)) = Z2 := by
    ext a b; rfl
  rw [hZ2_eq_m, hZ2_norm, mul_one]

set_option maxHeartbeats 400000 in
/-- **Example 1** (`ex:isit_chain`): Exact crossing strength `λ_H(L) = J` and
    `‖V‖_{π,∞} = ‖V‖_∞ = J` for the 1D TFIM split after site `r`. -/
theorem example_tfim (n : ℕ) (hn : 2 ≤ n) (r : ℕ) (hr : 1 ≤ r ∧ r ≤ n - 1)
    {J g : ℝ} (hJ : 0 < J) :
    let L : Finset (Fin n) := Finset.univ.filter fun v => v.1 < r
    let H := tfim n hn J g
    H.crossingStrength L = J ∧
      opNorm (H.crossingOp L) = J ∧
      projCrossNormInf (H.crossingOp L) = J := by
  intro L H
  have hℓ0_mem : (⟨r - 1, by omega⟩ : Fin (2 * n - 1)) ∈ H.crossingSet L := by
    simp only [LocalHamiltonian.crossingSet, Finset.mem_filter, Finset.mem_univ, true_and,
      H, tfim, tfimSupport]
    have hlt : r - 1 < n - 1 := by omega
    rw [dif_pos hlt]
    refine ⟨⟨⟨r - 1, by omega⟩, Finset.mem_inter.mpr ⟨by simp, by simp [L]; omega⟩⟩,
            ⟨⟨r, by omega⟩, Finset.mem_inter.mpr ⟨by simp [show r - 1 + 1 = r by omega],
              Finset.mem_compl.mpr (by simp [L])⟩⟩⟩
  have hcross_eq : H.crossingSet L = {⟨r - 1, by omega⟩} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hℓ0_mem, fun ℓ hℓ => ?_⟩
    simp only [LocalHamiltonian.crossingSet, Finset.mem_filter, Finset.mem_univ, true_and,
      H, tfim, tfimSupport] at hℓ
    by_cases hlt : ℓ.1 < n - 1
    · rw [dif_pos hlt] at hℓ
      obtain ⟨v1, hv1⟩ := hℓ.1
      obtain ⟨v2, hv2⟩ := hℓ.2
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_compl, L] at hv1 hv2
      have h1 : v1.1 < r := hv1.2
      have h2 : ¬v2.1 < r := hv2.2
      apply Fin.ext
      rcases hv1.1 with rfl | rfl <;> rcases hv2.1 with rfl | rfl <;> dsimp only at h1 h2 ⊢ <;> omega
    · rw [dif_neg hlt] at hℓ
      obtain ⟨v1, hv1⟩ := hℓ.1
      obtain ⟨v2, hv2⟩ := hℓ.2
      simp only [Finset.mem_inter, Finset.mem_singleton] at hv1 hv2
      have heq : v1 = v2 := by rw [hv1.1, hv2.1]
      exact absurd (heq ▸ hv1.2) (Finset.mem_compl.mp hv2.2)
  have hlocal_norm : opNorm (H.localTerm ⟨r - 1, by omega⟩) = J :=
    tfim_crossing_localTerm_opNorm n hn r hr hJ g
  have hlam : H.crossingStrength L = J := by
    rw [H.crossingStrength_eq_sum_local L, hcross_eq, Finset.sum_singleton, hlocal_norm]
  have hV_eq : H.crossingOp L = H.bipartTerm L ⟨r - 1, by omega⟩ := by
    rw [LocalHamiltonian.crossingOp, hcross_eq, Finset.sum_singleton]
  have hV_op : opNorm (H.crossingOp L) = J := by
    rw [hV_eq]; unfold LocalHamiltonian.bipartTerm LocalHamiltonian.term
    rw [opNorm_reindex, opNorm_embedLocal_eq _ (fun v => (H.siteDim_bounds v).1), hlocal_norm]
  have hV_pi_le : projCrossNormInf (H.crossingOp L) ≤ J := by
    rw [hV_eq]
    -- `V = -J • (Z_r ⊗ₖ Z_{r+1})`, a single product term!
    let hr_mem_R : (⟨r, by omega⟩ : Fin n) ∈ (Lᶜ : Finset (Fin n)) :=
      Finset.mem_compl.mpr (by simp [L])
    let hr_mem_L : (⟨r - 1, by omega⟩ : Fin n) ∈ L := by simp [L]; omega
    let ZL : Matrix (SubSpace H.siteDim L) (SubSpace H.siteDim L) ℂ :=
      fun a b => if ∀ v : L, v.1 ≠ ⟨r - 1, by omega⟩ → a v = b v then
        pauliZ (a ⟨⟨r - 1, by omega⟩, hr_mem_L⟩) (b ⟨⟨r - 1, by omega⟩, hr_mem_L⟩) else 0
    let ZR : Matrix (SubSpace H.siteDim Lᶜ) (SubSpace H.siteDim Lᶜ) ℂ :=
      fun a b => if ∀ v : ↥(Lᶜ), v.1 ≠ ⟨r, by omega⟩ → a v = b v then
        pauliZ (a ⟨⟨r, by omega⟩, hr_mem_R⟩) (b ⟨⟨r, by omega⟩, hr_mem_R⟩) else 0
    have hfact : H.bipartTerm L ⟨r - 1, by omega⟩ = ((-J : ℝ) : ℂ) • (ZL ⊗ₖ ZR) := by
      ext ⟨aL, aR⟩ ⟨bL, bR⟩
      simp only [LocalHamiltonian.bipartTerm, LocalHamiltonian.term, embedLocal,
        Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.kroneckerMap_apply, Matrix.of_apply, H, tfim, tfimSupport, tfimLocalTerm,
        dif_pos (show r - 1 < n - 1 by omega), splitSpaceEquiv_apply, splitSpaceEquiv_symm_apply, ZL, ZR]
      have hcond : (∀ v : Fin n, v ∉ ({⟨r - 1, by omega⟩, ⟨r - 1 + 1, by omega⟩} : Finset (Fin n)) →
          (if h : v ∈ L then aL ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin 2) =
          (if h : v ∈ L then bL ⟨v, h⟩ else bR ⟨v, Finset.mem_compl.mpr h⟩ : Fin 2)) ↔
          ((∀ v : L, v.1 ≠ ⟨r - 1, by omega⟩ → aL v = bL v) ∧
           (∀ v : ↥(Lᶜ), v.1 ≠ ⟨r, by omega⟩ → aR v = bR v)) := by
        constructor
        · intro hall
          refine ⟨fun ⟨v, hv⟩ hne => ?_, fun ⟨v, hv⟩ hne => ?_⟩
          · have hvL : v.1 < r := (Finset.mem_filter.mp hv).2
            have hn : v ∉ ({⟨r - 1, by omega⟩, ⟨r - 1 + 1, by omega⟩} : Finset (Fin n)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
              refine ⟨hne, fun he => ?_⟩
              have hv_eq := congrArg Fin.val he; dsimp only at hv_eq; omega
            simpa [hv] using hall v hn
          · have hvR : ¬v.1 < r := by simpa [L] using Finset.mem_compl.mp hv
            have hn : v ∉ ({⟨r - 1, by omega⟩, ⟨r - 1 + 1, by omega⟩} : Finset (Fin n)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
              refine ⟨fun he => ?_, fun he => hne (Fin.ext (by have hv_eq := congrArg Fin.val he; dsimp only at hv_eq ⊢; omega))⟩
              have hv_eq := congrArg Fin.val he; dsimp only at hv_eq; omega
            simpa [Finset.mem_compl.mp hv] using hall v hn
        · rintro ⟨h1, h2⟩ v hn
          simp only [Finset.mem_insert, Finset.mem_singleton] at hn; push_neg at hn
          by_cases hvL : v ∈ L
          · simpa [hvL] using h1 ⟨v, hvL⟩ hn.1
          · simpa [hvL] using h2 ⟨v, Finset.mem_compl.mpr hvL⟩
              (fun he => hn.2 (Fin.ext (by have hv_eq := congrArg Fin.val he; dsimp only at hv_eq ⊢; omega)))
      by_cases hc : ∀ v : Fin n, v ∉ ({⟨r - 1, by omega⟩, ⟨r - 1 + 1, by omega⟩} : Finset (Fin n)) →
          (if h : v ∈ L then aL ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin 2) =
          (if h : v ∈ L then bL ⟨v, h⟩ else bR ⟨v, Finset.mem_compl.mpr h⟩ : Fin 2)
      · obtain ⟨h1, h2⟩ := hcond.mp hc
        rw [if_pos hc, if_pos h1, if_pos h2]
        have hr1 : (⟨r - 1, by omega⟩ : Fin n) ∈ L := by simp [L]; omega
        have hr2 : (⟨r - 1 + 1, by omega⟩ : Fin n) ∉ L := by simp [L]; omega
        have hpa_idx : (⟨⟨r - 1 + 1, by omega⟩, Finset.mem_compl.mpr hr2⟩ : ↥(Lᶜ)) =
            ⟨⟨r, by omega⟩, hr_mem_R⟩ := Subtype.ext (Fin.ext (by dsimp only; omega))
        have hpa_eq : ∀ (x y : ↥(Lᶜ)), x = y →
            pauliZ (aR x) (bR x) = pauliZ (aR y) (bR y) := fun x y h => by subst h; rfl
        simp only [dif_pos hr1, dif_neg hr2]
        rw [hpa_eq _ _ hpa_idx]
      · rw [if_neg hc]
        by_cases h1 : ∀ v : L, v.1 ≠ ⟨r - 1, by omega⟩ → aL v = bL v
        · have h2 : ¬∀ v : ↥(Lᶜ), v.1 ≠ ⟨r, by omega⟩ → aR v = bR v := fun h2 => hc (hcond.mpr ⟨h1, h2⟩)
          rw [if_pos h1, if_neg h2]; ring
        · rw [if_neg h1]; ring
    have hzo : ∀ x y : Fin 2, x ≠ y → pauliZ x y = 0 := fun x y hxy => by
      fin_cases x <;> fin_cases y <;> simp [pauliZ] at hxy ⊢
    have hzd : ∀ x : Fin 2, pauliZ x x = if x.1 = 0 then (1 : ℂ) else -1 := fun x => by
      fin_cases x <;> simp [pauliZ]
    have hZL_le : opNorm ZL ≤ 1 := by
      refine opNorm_le_of_mulVec ZL zero_le_one fun x => ?_
      rw [one_mul]
      have hsq : ‖Matrix.toEuclideanLin ZL x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [euclidean_norm_sq, euclidean_norm_sq]
        let idx : L := ⟨⟨r - 1, by omega⟩, hr_mem_L⟩
        refine Finset.sum_congr rfl fun a _ => ?_
        have hmv : Matrix.toEuclideanLin ZL x a = (if (a idx).1 = 0 then (1 : ℂ) else -1) * x a := by
          simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, WithLp.equiv_symm_pi_apply, ZL]
          rw [Finset.sum_eq_single a]
          · simp only [implies_true, if_true]
            rw [hzd (a idx)]; rfl
          · intro b _ hb
            by_cases h1 : ∀ v : L, v.1 ≠ ⟨r - 1, by omega⟩ → a v = b v
            · have hi : a idx ≠ b idx := fun he => hb (funext fun v =>
                if hv : v = idx then hv ▸ he.symm else (h1 v (fun h => hv (Subtype.ext h))).symm)
              rw [if_pos h1, hzo _ _ hi, zero_mul]
            · rw [if_neg h1, zero_mul]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        rw [hmv]
        by_cases h0 : (a idx).1 = 0 <;> simp [h0]
      nlinarith [norm_nonneg (Matrix.toEuclideanLin ZL x), norm_nonneg x]
    have hZR_le : opNorm ZR ≤ 1 := by
      refine opNorm_le_of_mulVec ZR zero_le_one fun x => ?_
      rw [one_mul]
      have hsq : ‖Matrix.toEuclideanLin ZR x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [euclidean_norm_sq, euclidean_norm_sq]
        let idx : ↥(Lᶜ) := ⟨⟨r, by omega⟩, hr_mem_R⟩
        refine Finset.sum_congr rfl fun a _ => ?_
        have hmv : Matrix.toEuclideanLin ZR x a = (if (a idx).1 = 0 then (1 : ℂ) else -1) * x a := by
          simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, WithLp.equiv_symm_pi_apply, ZR]
          rw [Finset.sum_eq_single a]
          · simp only [implies_true, if_true]
            rw [hzd (a idx)]; rfl
          · intro b _ hb
            by_cases h1 : ∀ v : ↥(Lᶜ), v.1 ≠ ⟨r, by omega⟩ → a v = b v
            · have hi : a idx ≠ b idx := fun he => hb (funext fun v =>
                if hv : v = idx then hv ▸ he.symm else (h1 v (fun h => hv (Subtype.ext h))).symm)
              rw [if_pos h1, hzo _ _ hi, zero_mul]
            · rw [if_neg h1, zero_mul]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        rw [hmv]
        by_cases h0 : (a idx).1 = 0 <;> simp [h0]
      nlinarith [norm_nonneg (Matrix.toEuclideanLin ZR x), norm_nonneg x]
    rw [hfact]
    have hsm := projCrossNormInf_real_smul_le (-J) (ZL ⊗ₖ ZR)
    rw [abs_neg, abs_of_pos hJ] at hsm
    have h1 : opNorm ZL * opNorm ZR ≤ 1 :=
      mul_le_one₀ hZL_le (opNorm_nonneg ZR) hZR_le
    have h2 : projCrossNormInf (ZL ⊗ₖ ZR) ≤ 1 :=
      (projCrossNormInf_kronecker_le ZL ZR).trans h1
    have h3 : J * projCrossNormInf (ZL ⊗ₖ ZR) ≤ J * 1 := mul_le_mul_of_nonneg_left h2 hJ.le
    rw [mul_one] at h3
    exact hsm.trans h3
  have hV_pi : projCrossNormInf (H.crossingOp L) = J :=
    le_antisymm hV_pi_le (hV_op ▸ opNorm_le_projCrossNormInf (H.crossingOp L))
  exact ⟨hlam, hV_op, hV_pi⟩

end PurifiedGibbs
