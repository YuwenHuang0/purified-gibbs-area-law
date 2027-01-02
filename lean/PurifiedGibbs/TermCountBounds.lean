import PurifiedGibbs.LocalAreaLaws

/-!
# PurifiedGibbs.TermCountBounds

Formalizes **Proposition 2** (`prop:isit_term_count`):
1. **Commuting systems** (`prop_term_count_commuting`):
   If `[h_ℓ, h_{ℓ'}] = 0` for all `ℓ, ℓ'`, then `rank(ρ_{L L̄}) ≤ d^{2 · ⌊k/2⌋ · |𝒞(L)|}` and
   `S_α(Ψ_β; L L̄) ≤ 2 · ⌊k/2⌋ · |𝒞(L)| · log d` for all `α ∈ (0, ∞]` and `β ≥ 0`.
2. **High-temperature bounded-degree systems** (`prop_term_count_high_temp`):
   For `0 < α < 1/2`, degree `Δ ≥ 1`, `‖h_ℓ‖_∞ ≤ J`, and `0 ≤ β < 1 / (8 · k · Δ · J)`,
   there exists `g_α(β, |𝒞(L)|, d, k, Δ, J)` independent of `n`, `m`, and graph topology such that
   `S_α(Ψ_β; L L̄) ≤ g_α(β, |𝒞(L)|, d, k, Δ, J)`.
-/

open scoped BigOperators Matrix Kronecker ComplexOrder
open Matrix Complex Filter Topology
set_option linter.unusedSectionVars false

namespace PurifiedGibbs

private lemma reindex_mul_reindex {m n o m' n' o' R : Type*} [Fintype n] [Fintype n'] [Semiring R]
    (e₁ : m ≃ m') (e₂ : n ≃ n') (e₃ : o ≃ o') (M : Matrix m n R) (N : Matrix n o R) :
    Matrix.reindex e₁ e₂ M * Matrix.reindex e₂ e₃ N = Matrix.reindex e₁ e₃ (M * N) :=
  Matrix.submatrix_mul_equiv M N e₁.symm e₂.symm e₃.symm

/-! ### 1. Proposition 2(1): Commuting Local Hamiltonians -/

section Commuting

/-- Transport a `TensorDecomp` along an equality of matrices without changing `q` definitionally. -/
noncomputable def TensorDecomp.cast {IL IR : Type*} [Fintype IL] [DecidableEq IL] [Fintype IR] [DecidableEq IR]
    {M N : Matrix (IL × IR) (IL × IR) ℂ} (h : M = N) (D : TensorDecomp M) : TensorDecomp N :=
  ⟨D.q, D.A, D.B, h ▸ D.eq_sum⟩

/-- A `TensorDecomp` of a product `M * N` has length `D1.q * D2.q`. -/
noncomputable def TensorDecomp.mul {IL IR : Type*} [Fintype IL] [DecidableEq IL] [Fintype IR] [DecidableEq IR]
    {M N : Matrix (IL × IR) (IL × IR) ℂ} (D1 : TensorDecomp M) (D2 : TensorDecomp N) :
    TensorDecomp (M * N) where
  q := D1.q * D2.q
  A := fun idx =>
    let e := (finProdFinEquiv (m := D1.q) (n := D2.q)).symm idx
    D1.A e.1 * D2.A e.2
  B := fun idx =>
    let e := (finProdFinEquiv (m := D1.q) (n := D2.q)).symm idx
    D1.B e.1 * D2.B e.2
  eq_sum := by
    conv_lhs => rw [D1.eq_sum, D2.eq_sum]
    rw [Matrix.sum_mul]
    simp_rw [Matrix.mul_sum]
    rw [← Fintype.sum_prod_type (f := fun p : Fin D1.q × Fin D2.q =>
      (D1.A p.1 ⊗ₖ D1.B p.1) * (D2.A p.2 ⊗ₖ D2.B p.2))]
    refine ((finProdFinEquiv (m := D1.q) (n := D2.q)).symm.sum_comp _).symm.trans ?_
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [← Matrix.mul_kronecker_mul]

/-- A finite `TensorDecomp` of `M` bounds the rank of `bipartiteRearrange M * (bipartiteRearrange M)ᴴ`
    (and the number of nonzero eigenvalues!). -/
lemma card_pos_eigs_le_tensorDecomp {IL IR : Type*} [Fintype IL] [DecidableEq IL] [Nonempty IL]
    [Fintype IR] [DecidableEq IR] [Nonempty IR]
    {H : Matrix (IL × IR) (IL × IR) ℂ} (_hH : H.IsHermitian) (β : ℝ)
    (D : TensorDecomp (A_beta H β)) :
    ∃ S : Finset (IL × IL), S.card ≤ D.q ∧
      ∀ i : IL × IL, i ∉ S → (purifiedMarginalLL_isHermitian H β).eigenvalues i = 0 := by
  -- `C = bipartiteRearrange (A_β) = ∑_u vec(A_u) vec(B_u)ᴴ` factors through `ℂ^{D.q}`, so
  -- `ρ_{L L̄} = (Z_β⁻¹) • C Cᴴ` has range contained in `span { vec(A_u) | u : Fin D.q }`!
  set C := bipartiteRearrange (A_beta H β)
  set hρ := purifiedMarginalLL_isHermitian H β
  let U : Submodule ℂ (IL × IL → ℂ) :=
    Submodule.span ℂ (Set.range fun u : Fin D.q => fun p : IL × IL => D.A u p.1 p.2)
  have hfinrank_U : Module.finrank ℂ U ≤ D.q := by
    classical
    let S_gen : Finset (IL × IL → ℂ) :=
      Finset.univ.image (fun u : Fin D.q => fun p : IL × IL => D.A u p.1 p.2)
    have hU_eq : U = Submodule.span ℂ (S_gen : Set (IL × IL → ℂ)) := by
      dsimp only [U, S_gen]; rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rw [hU_eq]
    refine (finrank_span_le_card _).trans ?_
    have htf : (S_gen : Set _).toFinset = S_gen := by ext v; simp
    rw [htf]
    exact Finset.card_image_le.trans (by rw [Finset.card_fin])
  have hmem_U : ∀ x : IL × IL → ℂ, (purifiedMarginalLL H β).mulVec x ∈ U := by
    intro x
    have hC_app : ∀ p q, C p q = ∑ u : Fin D.q, D.A u p.1 p.2 * D.B u q.1 q.2 := fun ⟨iL, jL⟩ ⟨iR, jR⟩ => by
      change A_beta H β (iL, iR) (jL, jR) = _
      conv_lhs => rw [D.eq_sum]
      simp [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    have hmul : (purifiedMarginalLL H β).mulVec x =
        ∑ u : Fin D.q, ((Z_beta H β : ℂ)⁻¹ *
          ∑ r : IR × IR, D.B u r.1 r.2 * (Cᴴ.mulVec x r)) • (fun p : IL × IL => D.A u p.1 p.2) := by
      ext p
      change ((Z_beta H β : ℂ)⁻¹ • (C * Cᴴ)).mulVec x p = _
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply]
      have h1 : ∀ q : IL × IL, (∑ r : IR × IR, C p r * Cᴴ r q) =
          ∑ r : IR × IR, (∑ u : Fin D.q, D.A u p.1 p.2 * D.B u r.1 r.2) * Cᴴ r q :=
        fun q => Finset.sum_congr rfl fun r _ => by rw [hC_app p r]
      simp_rw [h1]
      calc ∑ q : IL × IL, ((Z_beta H β : ℂ)⁻¹ *
              ∑ r : IR × IR, (∑ u : Fin D.q, D.A u p.1 p.2 * D.B u r.1 r.2) * Cᴴ r q) * x q
          = ∑ u : Fin D.q, ((Z_beta H β : ℂ)⁻¹ *
              ∑ r : IR × IR, D.B u r.1 r.2 * ∑ q : IL × IL, Cᴴ r q * x q) * D.A u p.1 p.2 := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              have hL : ∀ q : IL × IL, (∑ r : IR × IR, ∑ u : Fin D.q, (Z_beta H β : ℂ)⁻¹ * (D.A u p.1 p.2 * D.B u r.1 r.2 * Cᴴ r q)) * x q =
                  ∑ r : IR × IR, ∑ u : Fin D.q, (Z_beta H β : ℂ)⁻¹ * (D.A u p.1 p.2 * D.B u r.1 r.2 * Cᴴ r q) * x q := by
                intro q; simp_rw [Finset.sum_mul]
              have hR : ∀ u : Fin D.q, (∑ r : IR × IR, ∑ q : IL × IL, (Z_beta H β : ℂ)⁻¹ * (D.B u r.1 r.2 * (Cᴴ r q * x q))) * D.A u p.1 p.2 =
                  ∑ r : IR × IR, ∑ q : IL × IL, (Z_beta H β : ℂ)⁻¹ * (D.B u r.1 r.2 * (Cᴴ r q * x q)) * D.A u p.1 p.2 := by
                intro u; simp_rw [Finset.sum_mul]
              simp_rw [hL, hR]
              calc ∑ q : IL × IL, ∑ r : IR × IR, ∑ u : Fin D.q,
                      (Z_beta H β : ℂ)⁻¹ * (D.A u p.1 p.2 * D.B u r.1 r.2 * Cᴴ r q) * x q
                  = ∑ q : IL × IL, ∑ u : Fin D.q, ∑ r : IR × IR,
                      (Z_beta H β : ℂ)⁻¹ * (D.A u p.1 p.2 * D.B u r.1 r.2 * Cᴴ r q) * x q :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ u : Fin D.q, ∑ q : IL × IL, ∑ r : IR × IR,
                      (Z_beta H β : ℂ)⁻¹ * (D.A u p.1 p.2 * D.B u r.1 r.2 * Cᴴ r q) * x q :=
                    Finset.sum_comm
                _ = ∑ u : Fin D.q, ∑ r : IR × IR, ∑ q : IL × IL,
                      (Z_beta H β : ℂ)⁻¹ * (D.A u p.1 p.2 * D.B u r.1 r.2 * Cᴴ r q) * x q :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ u : Fin D.q, ∑ r : IR × IR, ∑ q : IL × IL,
                      (Z_beta H β : ℂ)⁻¹ * (D.B u r.1 r.2 * (Cᴴ r q * x q)) * D.A u p.1 p.2 :=
                    Finset.sum_congr rfl fun u _ =>
                      Finset.sum_congr rfl fun r _ =>
                        Finset.sum_congr rfl fun q _ => by ring
        _ = _ := rfl
    rw [hmul]
    exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  let S : Finset (IL × IL) := Finset.univ.filter fun i => hρ.eigenvalues i ≠ 0
  have hS_card : S.card ≤ D.q := by
    have hli : LinearIndependent ℂ (fun i : S => hρ.eigenvectorBasis i.1) :=
      (hρ.eigenvectorBasis.toBasis.linearIndependent).comp Subtype.val Subtype.val_injective
    have hsub : ∀ i : S, (hρ.eigenvectorBasis i.1 : IL × IL → ℂ) ∈ U := fun i => by
      have heig : (purifiedMarginalLL H β).mulVec (hρ.eigenvectorBasis i.1 : IL × IL → ℂ) =
          (hρ.eigenvalues i.1 : ℂ) • (hρ.eigenvectorBasis i.1 : IL × IL → ℂ) := by
        exact hρ.mulVec_eigenvectorBasis i.1
      have hne : (hρ.eigenvalues i.1 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp i.2).2
      have hmem := hmem_U (hρ.eigenvectorBasis i.1 : IL × IL → ℂ)
      rw [heig] at hmem
      have hinv := Submodule.smul_mem U ((hρ.eigenvalues i.1 : ℂ)⁻¹) hmem
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hinv
    let liU : LinearIndependent ℂ (fun i : S => (⟨hρ.eigenvectorBasis i.1, hsub i⟩ : U)) :=
      LinearIndependent.of_comp U.subtype (by simpa using hli)
    calc S.card = Fintype.card S := (Fintype.card_coe S).symm
      _ ≤ Module.finrank ℂ U := liU.fintype_card_le_finrank
      _ ≤ D.q := hfinrank_U
  refine ⟨S, hS_card, fun i hi => ?_⟩
  by_contra hne
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)

set_option maxHeartbeats 400000 in
/-- **Proposition 2(1)** (`prop:isit_term_count`, item 1):
    For any pairwise-commuting `k`-local Hamiltonian `H`, `rank(ρ_{L L̄}) ≤ d^{2 · ⌊k/2⌋ · |𝒞(L)|}`
    and `S_α(Ψ_β; L L̄) ≤ 2 · ⌊k/2⌋ · |𝒞(L)| · log d` for all `α ∈ (0, ∞]` and `β ≥ 0`. -/
theorem prop_term_count_commuting {n m d k : ℕ} (H : LocalHamiltonian n m d k)
    (L : Finset (Fin n)) (hcomm : ∀ ℓ₁ ℓ₂ : Fin m, H.term ℓ₁ * H.term ℓ₂ = H.term ℓ₂ * H.term ℓ₁)
    {β : ℝ} (_hβ : 0 ≤ β) :
    let B := (H.crossingSet L).card
    (purifiedMarginalLL (H.bipartOp L) β).rank ≤ d ^ (2 * (k / 2) * B) ∧
    (∀ α : ℝ, 0 < α →
      purifiedRenyi (H.bipartOp L) β α ≤ (2 * (k / 2) * B : ℕ) * Real.log (d : ℝ)) ∧
    (purifiedMinEntropy (H.bipartOp L) β ≤ (2 * (k / 2) * B : ℕ) * Real.log (d : ℝ)) := by
  intro B
  haveI : Nonempty (SubSpace H.siteDim L) := instNonemptySubSpace H.siteDim (fun v => (H.siteDim_bounds v).1) L
  haveI : Nonempty (SubSpace H.siteDim Lᶜ) := instNonemptySubSpace H.siteDim (fun v => (H.siteDim_bounds v).1) Lᶜ
  have hcomm_b : ∀ ℓ₁ ℓ₂ : Fin m,
      H.bipartTerm L ℓ₁ * H.bipartTerm L ℓ₂ = H.bipartTerm L ℓ₂ * H.bipartTerm L ℓ₁ := fun ℓ₁ ℓ₂ => by
    unfold LocalHamiltonian.bipartTerm
    rw [reindex_mul_reindex, reindex_mul_reindex, hcomm ℓ₁ ℓ₂]
  -- Pairwise commutativity implies `exp(-β/2 * H) = exp(-β/2 * H_0) * ∏_{ℓ ∈ C(L)} exp(-β/2 * h_ℓ)`.
  let T := H.canonicalDecomp L
  have hcomm_H0 : ∀ ℓ : Fin m,
      decoupledOp T.KL T.KR * H.bipartTerm L ℓ = H.bipartTerm L ℓ * decoupledOp T.KL T.KR := by
    intro ℓ
    have hH0_sum : decoupledOp T.KL T.KR = ∑ ℓ' ∈ (H.crossingSet L)ᶜ, H.bipartTerm L ℓ' := by
      have htot : H.bipartOp L = ∑ ℓ' : Fin m, H.bipartTerm L ℓ' := by
        ext p q; simp [LocalHamiltonian.bipartOp, LocalHamiltonian.fullOp,
          LocalHamiltonian.bipartTerm, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply]
      have hsplit := Finset.sum_add_sum_compl (H.crossingSet L) (fun ℓ' => H.bipartTerm L ℓ')
      have heq : decoupledOp T.KL T.KR + ∑ ℓ' ∈ H.crossingSet L, H.bipartTerm L ℓ' =
          ∑ ℓ' : Fin m, H.bipartTerm L ℓ' := T.eq_sum.trans htot
      rw [← eq_sub_iff_add_eq] at heq
      rw [heq, ← hsplit]; abel
    rw [hH0_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ' _ => hcomm_b ℓ' ℓ
  -- Each local `boltzmannOp (H.bipartTerm L ℓ) (β/2)` admits a `TensorDecomp` of length `≤ d^{2(k/2)}`
  -- because `exp(-t h_ℓ) = embedLocal (exp(-t localTerm_ℓ))`!
  have hlocal_decomp : ∀ ℓ : Fin m, ∃ D : TensorDecomp (boltzmannOp (H.bipartTerm L ℓ) (β / 2)),
      D.q ≤ d ^ (2 * (k / 2)) := by
    intro ℓ
    have hsub : ∀ p : ℕ, (H.bipartTerm L ℓ) ^ p =
        Matrix.reindex (splitSpaceEquiv H.siteDim L) (splitSpaceEquiv H.siteDim L)
          (embedLocal H.siteDim (H.support ℓ) ((H.localTerm ℓ) ^ p)) := fun p => by
      induction p with
      | zero =>
        ext p q
        simp only [pow_zero, Matrix.one_apply, embedLocal, Matrix.reindex_apply, Matrix.submatrix_apply]
        by_cases hpq : p = q
        · subst hpq; simp
        · simp only [if_neg hpq]
          by_cases hc : ∀ v : Fin n, v ∉ H.support ℓ →
              (splitSpaceEquiv H.siteDim L).symm p v = (splitSpaceEquiv H.siteDim L).symm q v
          · rw [if_pos hc]
            have hne : (fun v : H.support ℓ => (splitSpaceEquiv H.siteDim L).symm p v.1) ≠
                (fun v : H.support ℓ => (splitSpaceEquiv H.siteDim L).symm q v.1) := by
              intro he; apply hpq
              apply (splitSpaceEquiv H.siteDim L).symm.injective
              funext v
              by_cases hv : v ∈ H.support ℓ
              · exact congrFun he ⟨v, hv⟩
              · exact hc v hv
            exact (if_neg (by simpa [splitSpaceEquiv] using hne)).symm
          · rw [if_neg hc]
      | succ p ih =>
        rw [pow_succ, ih, pow_succ]
        unfold LocalHamiltonian.bipartTerm LocalHamiltonian.term
        rw [reindex_mul_reindex]
        congr 1
        ext f g
        simp only [Matrix.mul_apply, embedLocal]
        by_cases hc : ∀ v : Fin n, v ∉ H.support ℓ → f v = g v
        · rw [if_pos hc]
          have hsum : ∑ h : FullSpace H.siteDim,
              (if ∀ v : Fin n, v ∉ H.support ℓ → f v = h v then
                ((H.localTerm ℓ) ^ p) (fun v => f v.1) (fun v => h v.1) else 0) *
              (if ∀ v : Fin n, v ∉ H.support ℓ → h v = g v then
                (H.localTerm ℓ) (fun v => h v.1) (fun v => g v.1) else 0) =
              ∑ a : SubSpace H.siteDim (H.support ℓ),
                ((H.localTerm ℓ) ^ p) (fun v => f v.1) a * (H.localTerm ℓ) a (fun v => g v.1) := by
            let e := splitSpaceEquiv H.siteDim (H.support ℓ)
            rw [← e.symm.sum_comp, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single (e f).2]
            · have h1 : ∀ v : Fin n, v ∉ H.support ℓ → f v = e.symm (a, (e f).2) v := fun v hv => by
                simp [e, splitSpaceEquiv, hv]
              have h2 : ∀ v : Fin n, v ∉ H.support ℓ → e.symm (a, (e f).2) v = g v := fun v hv => by
                rw [← h1 v hv, hc v hv]
              rw [if_pos h1, if_pos h2]
              have ha_eq : (fun v : H.support ℓ => e.symm (a, (e f).2) v.1) = a := by
                funext ⟨v, hv⟩; simp [e, splitSpaceEquiv, hv]
              rw [ha_eq]
            · intro b _ hb
              have hnot : ¬∀ v : Fin n, v ∉ H.support ℓ → f v = e.symm (a, b) v := by
                intro hall; apply hb; funext ⟨v, hv⟩
                have := hall v (Finset.mem_compl.mp hv)
                simpa [e, splitSpaceEquiv, Finset.mem_compl.mp hv] using this.symm
              rw [if_neg hnot, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          exact hsum
        · rw [if_neg hc]
          refine Finset.sum_eq_zero fun h _ => ?_
          by_cases h1 : ∀ v : Fin n, v ∉ H.support ℓ → f v = h v
          · have h2 : ¬∀ v : Fin n, v ∉ H.support ℓ → h v = g v :=
              fun h2 => hc fun v hv => (h1 v hv).trans (h2 v hv)
            rw [if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
    have hboltz_eq : boltzmannOp (H.bipartTerm L ℓ) (β / 2) =
        Matrix.reindex (splitSpaceEquiv H.siteDim L) (splitSpaceEquiv H.siteDim L)
          (embedLocal H.siteDim (H.support ℓ) (boltzmannOp (H.localTerm ℓ) (β / 2))) := by
      let φ : Matrix (SubSpace H.siteDim (H.support ℓ)) (SubSpace H.siteDim (H.support ℓ)) ℂ →ₗ[ℂ]
          Matrix (SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ)
            (SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ) ℂ :=
        { toFun := fun M => Matrix.reindex (splitSpaceEquiv H.siteDim L) (splitSpaceEquiv H.siteDim L)
            (embedLocal H.siteDim (H.support ℓ) M)
          map_add' := fun M N => by
            ext p q; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, embedLocal]
            split_ifs <;> simp
          map_smul' := fun c M => by
            ext p q; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
              smul_eq_mul, embedLocal, RingHom.id_apply]
            split_ifs <;> simp }
      have hφ1 : φ 1 = 1 := by
        ext p q
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_apply, embedLocal,
          Matrix.reindex_apply, Matrix.submatrix_apply]
        by_cases hpq : p = q
        · subst hpq; simp
        · simp only [if_neg hpq]
          by_cases hc : ∀ v : Fin n, v ∉ H.support ℓ →
              (splitSpaceEquiv H.siteDim L).symm p v = (splitSpaceEquiv H.siteDim L).symm q v
          · rw [if_pos hc]
            have hne : (fun v : H.support ℓ => (splitSpaceEquiv H.siteDim L).symm p v.1) ≠
                (fun v : H.support ℓ => (splitSpaceEquiv H.siteDim L).symm q v.1) := fun he => by
              apply hpq; apply (splitSpaceEquiv H.siteDim L).symm.injective; funext v
              exact if hv : v ∈ H.support ℓ then congrFun he ⟨v, hv⟩ else hc v hv
            exact if_neg (by simpa [splitSpaceEquiv] using hne)
          · rw [if_neg hc]
      have hφm : ∀ M N, φ (M * N) = φ M * φ N := fun M N => by
        ext p q
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.mul_apply, embedLocal]
        by_cases hc : ∀ v : Fin n, v ∉ H.support ℓ →
            (splitSpaceEquiv H.siteDim L).symm p v = (splitSpaceEquiv H.siteDim L).symm q v
        · rw [if_pos hc]
          let f := (splitSpaceEquiv H.siteDim L).symm p
          let g := (splitSpaceEquiv H.siteDim L).symm q
          let e := splitSpaceEquiv H.siteDim (H.support ℓ)
          calc (∑ a : SubSpace H.siteDim (H.support ℓ), M (fun v => f v.1) a * N a (fun v => g v.1))
              = ∑ r : SubSpace H.siteDim (H.support ℓ) × SubSpace H.siteDim (H.support ℓ)ᶜ,
                  (if ∀ v : Fin n, v ∉ H.support ℓ → f v = e.symm r v then M (fun v => f v.1) (fun v => e.symm r v.1) else 0) *
                  (if ∀ v : Fin n, v ∉ H.support ℓ → e.symm r v = g v then N (fun v => e.symm r v.1) (fun v => g v.1) else 0) := by
                  rw [Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_eq_single (e f).2]
                  · have h1 : ∀ v, v ∉ H.support ℓ → f v = e.symm (a, (e f).2) v := fun v hv => by simp [e, splitSpaceEquiv, hv]
                    have h2 : ∀ v, v ∉ H.support ℓ → e.symm (a, (e f).2) v = g v := fun v hv =>
                      (h1 v hv).symm.trans (hc v hv)
                    rw [if_pos h1, if_pos h2]
                    have ha_eq : (fun v : H.support ℓ => e.symm (a, (e f).2) v.1) = a := by
                      funext ⟨v, hv⟩; simp [e, splitSpaceEquiv, hv]
                    rw [ha_eq]
                  · intro b _ hb
                    have hnot : ¬∀ v, v ∉ H.support ℓ → f v = e.symm (a, b) v := fun hall => hb (funext fun ⟨v, hv⟩ => by
                      simpa [e, splitSpaceEquiv, Finset.mem_compl.mp hv] using (hall v (Finset.mem_compl.mp hv)).symm)
                    rw [if_neg hnot, zero_mul]
                  · intro h; exact absurd (Finset.mem_univ _) h
            _ = _ :=
                  (e.symm.sum_comp (fun h =>
                    (if ∀ v, v ∉ H.support ℓ → f v = h v then M (fun v => f v.1) (fun v => h v.1) else 0) *
                    (if ∀ v, v ∉ H.support ℓ → h v = g v then N (fun v => h v.1) (fun v => g v.1) else 0))).trans
                  ((splitSpaceEquiv H.siteDim L).symm.sum_comp (fun h =>
                    (if ∀ v, v ∉ H.support ℓ → f v = h v then M (fun v => f v.1) (fun v => h v.1) else 0) *
                    (if ∀ v, v ∉ H.support ℓ → h v = g v then N (fun v => h v.1) (fun v => g v.1) else 0))).symm
        · rw [if_neg hc]
          symm; refine Finset.sum_eq_zero fun r _ => ?_
          by_cases h1 : ∀ v : Fin n, v ∉ H.support ℓ →
              (splitSpaceEquiv H.siteDim L).symm p v = (splitSpaceEquiv H.siteDim L).symm r v
          · have h2 : ¬∀ v : Fin n, v ∉ H.support ℓ →
                (splitSpaceEquiv H.siteDim L).symm r v = (splitSpaceEquiv H.siteDim L).symm q v :=
              fun h2 => hc fun v hv => (h1 v hv).trans (h2 v hv)
            rw [if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
      unfold boltzmannOp
      have harg : φ ((-((β / 2 : ℝ) : ℂ)) • H.localTerm ℓ) = (-((β / 2 : ℝ) : ℂ)) • H.bipartTerm L ℓ := by
        ext p q
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, smul_eq_mul,
          LocalHamiltonian.bipartTerm, LocalHamiltonian.term, embedLocal,
          Matrix.reindex_apply, Matrix.submatrix_apply]
        split_ifs <;> simp
      rw [← harg]
      exact map_exp_matrix φ hφ1 hφm _
    let H' : LocalHamiltonian n m d k :=
      { H with
        localTerm := fun j => boltzmannOp (H.localTerm j) (β / 2)
        localTerm_herm := fun j => boltzmannOp_isHermitian (H.localTerm_herm j) (β / 2) }
    have hmatch : H'.bipartTerm L ℓ = boltzmannOp (H.bipartTerm L ℓ) (β / 2) := hboltz_eq.symm
    obtain ⟨D, hq, _⟩ := term_tensorDecomp_small_left H' L ℓ
    exact ⟨D.cast hmatch, hq⟩
  -- Build a `TensorDecomp` of `A_beta (H.bipartOp L) β` of length `≤ d^{2 (k/2) B}` by induction on `H.crossingSet L`.
  have hprod_decomp : ∀ (s : Finset (Fin m)),
      ∃ M : Matrix (SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ)
          (SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ) ℂ,
      M = boltzmannOp (∑ ℓ ∈ s, H.bipartTerm L ℓ) (β / 2) ∧
      ∃ D : TensorDecomp M, D.q ≤ d ^ (2 * (k / 2) * s.card) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, by simp [boltzmannOp, NormedSpace.exp_zero], ⟨1, fun _ => 1, fun _ => 1, by simp [Matrix.one_kronecker_one]⟩, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨Ms, hMs_eq, Ds, hDs_q⟩ := ih
      obtain ⟨Da, hDa_q⟩ := hlocal_decomp a
      have hcomm_as : Commute ((-((β / 2 : ℝ) : ℂ)) • H.bipartTerm L a)
          ((-((β / 2 : ℝ) : ℂ)) • ∑ ℓ ∈ s, H.bipartTerm L ℓ) :=
        Commute.smul_left (Commute.smul_right
          (Commute.sum_right _ _ _ fun ℓ _ => hcomm_b a ℓ) _) _
      have heq_ins : boltzmannOp (∑ ℓ ∈ insert a s, H.bipartTerm L ℓ) (β / 2) =
          boltzmannOp (H.bipartTerm L a) (β / 2) * Ms := by
        rw [hMs_eq, Finset.sum_insert ha]
        unfold boltzmannOp
        rw [smul_add, exp_add_of_commute_matrix hcomm_as]
      refine ⟨_, rfl, (Da.mul Ds).cast heq_ins.symm, ?_⟩
      change Da.q * Ds.q ≤ d ^ (2 * (k / 2) * (insert a s).card)
      rw [Finset.card_insert_of_not_mem ha, mul_add, mul_one, pow_add, mul_comm (d ^ (2 * (k / 2) * s.card))]
      exact Nat.mul_le_mul hDa_q hDs_q
  obtain ⟨MV, hMV_eq, DV, hDV_q⟩ := hprod_decomp (H.crossingSet L)
  have hA_fact : A_beta (H.bipartOp L) β =
      (boltzmannOp T.KL (β / 2) ⊗ₖ boltzmannOp T.KR (β / 2)) * MV := by
    have heq : H.bipartOp L = decoupledOp T.KL T.KR + H.crossingOp L := T.eq_sum.symm
    have hcomm_0V : Commute ((-((β / 2 : ℝ) : ℂ)) • decoupledOp T.KL T.KR)
        ((-((β / 2 : ℝ) : ℂ)) • H.crossingOp L) :=
      Commute.smul_left (Commute.smul_right
        (Commute.sum_right _ _ _ fun ℓ _ => hcomm_H0 ℓ) _) _
    have hA_eq : A_beta (H.bipartOp L) β =
        boltzmannOp (decoupledOp T.KL T.KR + H.crossingOp L) (β / 2) :=
      congrArg (fun X => boltzmannOp X (β / 2)) heq
    rw [hA_eq, hMV_eq]
    unfold boltzmannOp
    rw [smul_add, exp_add_of_commute_matrix hcomm_0V]
    change boltzmannOp (decoupledOp T.KL T.KR) (β / 2) * boltzmannOp (H.crossingOp L) (β / 2) = _
    rw [decoupledOp, boltzmannOp_kronecker_sum, LocalHamiltonian.crossingOp]; rfl
  let D0 : TensorDecomp (boltzmannOp T.KL (β / 2) ⊗ₖ boltzmannOp T.KR (β / 2)) :=
    ⟨1, fun _ => boltzmannOp T.KL (β / 2), fun _ => boltzmannOp T.KR (β / 2), by simp⟩
  let D_full : TensorDecomp (A_beta (H.bipartOp L) β) := (D0.mul DV).cast hA_fact.symm
  have hD_len : D_full.q ≤ d ^ (2 * (k / 2) * B) := by
    change 1 * DV.q ≤ d ^ (2 * (k / 2) * B)
    rw [one_mul]; exact hDV_q
  obtain ⟨S, hS_card, hS_supp⟩ := card_pos_eigs_le_tensorDecomp (H.bipartOp_isHermitian L) β D_full
  have hS_le : S.card ≤ d ^ (2 * (k / 2) * B) := hS_card.trans hD_len
  have hrank : (purifiedMarginalLL (H.bipartOp L) β).rank ≤ d ^ (2 * (k / 2) * B) := by
    -- Rank of Hermitian matrix = number of nonzero eigenvalues ≤ S.card!
    set hρ := purifiedMarginalLL_isHermitian (H.bipartOp L) β
    have hspec := hermitian_spectral_eq hρ
    rw [hspec]
    have hr1 : ((hρ.eigenvectorUnitary : Matrix _ _ ℂ) *
        Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
        (hρ.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ).rank ≤
        (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ))).rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have hr2 : (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ))).rank ≤ S.card := by
      rw [Matrix.rank_diagonal]
      have hsub : Fintype.card {i // (hρ.eigenvalues i : ℂ) ≠ 0} ≤ S.card := by
        calc Fintype.card {i // (hρ.eigenvalues i : ℂ) ≠ 0}
            = (Finset.univ.filter fun i => (hρ.eigenvalues i : ℂ) ≠ 0).card :=
                Fintype.card_subtype _
          _ ≤ S.card := Finset.card_le_card fun i hi => by
                by_contra hns
                have h0 := hS_supp i hns
                exact (Finset.mem_filter.mp hi).2 (by simp [h0])
      exact hsub
    exact (hr1.trans hr2).trans hS_le
  have hS_ne : 0 < S.card := by
    by_contra h0
    have he : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
    have hsum := purifiedMarginalLL_eigs_sum (H.bipartOp_isHermitian L) β
    have hz : ∑ i, (purifiedMarginalLL_isHermitian (H.bipartOp L) β).eigenvalues i = 0 :=
      Finset.sum_eq_zero fun i _ => hS_supp i (by simp [he])
    linarith
  have hlog_le : Real.log (S.card : ℝ) ≤ (2 * (k / 2) * B : ℕ) * Real.log (d : ℝ) := by
    have := Real.log_le_log (Nat.cast_pos.mpr hS_ne) (by exact_mod_cast hS_le : (S.card : ℝ) ≤ (d : ℝ) ^ (2 * (k / 2) * B))
    rwa [Real.log_pow] at this
  refine ⟨hrank, fun α hα => ?_, ?_⟩
  · exact (renyiEntropy_le_log_support_card hα
      (purifiedMarginalLL_eigs_nonneg (H.bipartOp_isHermitian L) β)
      (purifiedMarginalLL_eigs_sum (H.bipartOp_isHermitian L) β) hS_supp).trans hlog_le
  · exact (minEntropy_le_log_support_card
      (purifiedMarginalLL_eigs_nonneg (H.bipartOp_isHermitian L) β)
      (purifiedMarginalLL_eigs_sum (H.bipartOp_isHermitian L) β) hS_supp).trans hlog_le

end Commuting

/-! ### 2. Proposition 2(2): High-Temperature Bounded-Degree Systems -/

section HighTemp

/-- Commutator `ad_A(B) = A * B - B * A`. -/
noncomputable def adOp {m : Type*} [Fintype m] (A B : Matrix m m ℂ) : Matrix m m ℂ :=
  A * B - B * A

/-- Iterated commutator `ad_A^r(B)`. -/
noncomputable def nestedAd {m : Type*} [Fintype m] (A : Matrix m m ℂ) : ℕ → Matrix m m ℂ → Matrix m m ℂ
  | 0, B => B
  | r + 1, B => adOp A (nestedAd A r B)

lemma opNorm_adOp_le {m : Type*} [Fintype m] [DecidableEq m] (A B : Matrix m m ℂ) :
    opNorm (adOp A B) ≤ 2 * opNorm A * opNorm B := by
  unfold adOp
  have h1 := opNorm_add_le (A * B) (-(B * A))
  have hneg : opNorm (-(B * A)) = opNorm (B * A) := by
    have : -(B * A) = ((-1 : ℝ) : ℂ) • (B * A) := by ext i j; simp
    rw [this, opNorm_real_smul]; simp
  rw [hneg, ← sub_eq_add_neg] at h1
  have h2 := opNorm_mul_le A B
  have h3 := opNorm_mul_le B A
  linarith

lemma adOp_add_left {m : Type*} [Fintype m] (A1 A2 B : Matrix m m ℂ) :
    adOp (A1 + A2) B = adOp A1 B + adOp A2 B := by
  simp only [adOp, add_mul, mul_add]; abel

lemma adOp_add_right {m : Type*} [Fintype m] (A B1 B2 : Matrix m m ℂ) :
    adOp A (B1 + B2) = adOp A B1 + adOp A B2 := by
  simp only [adOp, mul_add, add_mul]; abel

lemma adOp_sum_left {ι m : Type*} [Fintype m] (s : Finset ι) (A : ι → Matrix m m ℂ) (B : Matrix m m ℂ) :
    adOp (∑ i ∈ s, A i) B = ∑ i ∈ s, adOp (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [adOp]
  | @insert a s ha ih => rw [Finset.sum_insert ha, adOp_add_left, ih, Finset.sum_insert ha]

lemma nestedAd_sum_right {ι m : Type*} [Fintype m] (A : Matrix m m ℂ) (r : ℕ)
    (s : Finset ι) (B : ι → Matrix m m ℂ) :
    nestedAd A r (∑ i ∈ s, B i) = ∑ i ∈ s, nestedAd A r (B i) := by
  classical
  have had_sum : ∀ (t : Finset ι) (f : ι → Matrix m m ℂ),
      adOp A (∑ i ∈ t, f i) = ∑ i ∈ t, adOp A (f i) := fun t f => by
    induction t using Finset.induction_on with
    | empty => simp [adOp]
    | @insert a t ha iht => rw [Finset.sum_insert ha, adOp_add_right, iht, Finset.sum_insert ha]
  induction r with
  | zero => rfl
  | succ r ih =>
    change adOp A (nestedAd A r (∑ i ∈ s, B i)) = ∑ i ∈ s, adOp A (nestedAd A r (B i))
    rw [ih, had_sum]

/-- Binomial expansion of `ad_{HL ⊗ 1 + 1 ⊗ HR}^r (A ⊗ B) / r!`:
    produces a `TensorDecomp` of length `r + 1`! -/
lemma nestedAd_decoupled_decomp {IL IR : Type*} [Fintype IL] [DecidableEq IL]
    [Fintype IR] [DecidableEq IR]
    (HL : Matrix IL IL ℂ) (HR : Matrix IR IR ℂ) (r : ℕ)
    (A : Matrix IL IL ℂ) (B : Matrix IR IR ℂ) :
    nestedAd (decoupledOp HL HR) r (A ⊗ₖ B) =
      ∑ a : Fin (r + 1),
        ((Nat.choose r a.1 : ℝ) : ℂ) • (nestedAd HL a.1 A ⊗ₖ nestedAd HR (r - a.1) B) := by
  have hL : ∀ X Y, adOp (HL ⊗ₖ (1 : Matrix IR IR ℂ)) (X ⊗ₖ Y) = adOp HL X ⊗ₖ Y := fun X Y => by
    simp only [adOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    ext ⟨i, a⟩ ⟨j, b⟩; simp [Matrix.kroneckerMap_apply]; ring
  have hR : ∀ X Y, adOp ((1 : Matrix IL IL ℂ) ⊗ₖ HR) (X ⊗ₖ Y) = X ⊗ₖ adOp HR Y := fun X Y => by
    simp only [adOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    ext ⟨i, a⟩ ⟨j, b⟩; simp [Matrix.kroneckerMap_apply]; ring
  induction r with
  | zero =>
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.choose_zero_right, Nat.sub_self,
      Nat.cast_one, Complex.ofReal_one, one_smul]
    rfl
  | succ r ih =>
    change adOp (decoupledOp HL HR) (nestedAd (decoupledOp HL HR) r (A ⊗ₖ B)) = _
    rw [ih]
    have hstep : ∀ a : Fin (r + 1),
        adOp (decoupledOp HL HR) (((Nat.choose r a.1 : ℝ) : ℂ) •
          (nestedAd HL a.1 A ⊗ₖ nestedAd HR (r - a.1) B)) =
        ((Nat.choose r a.1 : ℝ) : ℂ) • (nestedAd HL (a.1 + 1) A ⊗ₖ nestedAd HR (r - a.1) B) +
        ((Nat.choose r a.1 : ℝ) : ℂ) • (nestedAd HL a.1 A ⊗ₖ nestedAd HR (r - a.1 + 1) B) := fun a => by
      have hsm : ∀ (c : ℂ) M, adOp (decoupledOp HL HR) (c • M) = c • adOp (decoupledOp HL HR) M :=
        fun c M => by simp only [adOp, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      rw [hsm, decoupledOp, adOp_add_left, hL, hR, smul_add]; rfl
    have hlin : ∀ (s : Finset (Fin (r + 1))) (f : Fin (r + 1) → Matrix (IL × IR) (IL × IR) ℂ),
        adOp (decoupledOp HL HR) (∑ a ∈ s, f a) = ∑ a ∈ s, adOp (decoupledOp HL HR) (f a) := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp [adOp]
      | @insert x s hx ihs => rw [Finset.sum_insert hx, adOp_add_right, ihs, Finset.sum_insert hx]
    rw [hlin]
    simp_rw [hstep, Finset.sum_add_distrib]
    -- Pascal's identity!
    ext p q
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_succ (n := r + 1)]
    have h1 := Fin.sum_univ_castSucc (n := r) (fun a : Fin (r + 1) =>
      ((Nat.choose r a.1 : ℝ) : ℂ) * (nestedAd HL (a.1 + 1) A ⊗ₖ nestedAd HR (r - a.1) B) p q)
    have h2 := Fin.sum_univ_succ (n := r) (fun a : Fin (r + 1) =>
      ((Nat.choose r a.1 : ℝ) : ℂ) * (nestedAd HL a.1 A ⊗ₖ nestedAd HR (r - a.1 + 1) B) p q)
    rw [h1, h2]
    simp only [Fin.val_zero, Fin.val_last, Fin.val_succ, Fin.coe_castSucc, Nat.choose_zero_right,
      Nat.choose_self, Nat.sub_self, Nat.sub_zero, Nat.cast_one, Complex.ofReal_one, one_mul,
      show ∀ k : ℕ, r + 1 - (k + 1) = r - k by intros k; omega]
    have hcomb : ∑ a : Fin r, ((Nat.choose r a.1 : ℝ) : ℂ) *
          (nestedAd HL (a.1 + 1) A ⊗ₖ nestedAd HR (r - a.1) B) p q +
        ∑ a : Fin r, ((Nat.choose r (a.1 + 1) : ℝ) : ℂ) *
          (nestedAd HL (a.1 + 1) A ⊗ₖ nestedAd HR (r - (a.1 + 1) + 1) B) p q =
        ∑ a : Fin r, ((Nat.choose (r + 1) (a.1 + 1) : ℝ) : ℂ) *
          (nestedAd HL (a.1 + 1) A ⊗ₖ nestedAd HR (r - a.1) B) p q := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show r - (a.1 + 1) + 1 = r - a.1 by omega, ← add_mul, Nat.choose_succ_succ]
      push_cast; ring
    have hrhs : ∑ i : Fin (r + 1), ((Nat.choose (r + 1) (i.1 + 1) : ℝ) : ℂ) *
          (nestedAd HL (i.1 + 1) A ⊗ₖ nestedAd HR (r - i.1) B) p q =
        ∑ a : Fin r, ((Nat.choose (r + 1) (a.1 + 1) : ℝ) : ℂ) *
          (nestedAd HL (a.1 + 1) A ⊗ₖ nestedAd HR (r - a.1) B) p q +
        (nestedAd HL (r + 1) A ⊗ₖ nestedAd HR 0 B) p q := by
      rw [Fin.sum_univ_castSucc]; simp [Nat.choose_self]
    rw [hrhs, ← hcomb]; ring

/-- Predicate: a full matrix `M` acts strictly on a subset `S ⊆ Fin n` (i.e. equals `embedLocal` of some matrix on `S`). -/
def SupportedOn {n : ℕ} (siteDim : Fin n → ℕ) (S : Finset (Fin n))
    (M : Matrix (FullSpace siteDim) (FullSpace siteDim) ℂ) : Prop :=
  ∃ h : Matrix (SubSpace siteDim S) (SubSpace siteDim S) ℂ, M = embedLocal siteDim S h

lemma supportedOn_mono {n : ℕ} (siteDim : Fin n → ℕ) {S T : Finset (Fin n)} (hST : S ⊆ T)
    {M : Matrix (FullSpace siteDim) (FullSpace siteDim) ℂ} (hM : SupportedOn siteDim S M) :
    SupportedOn siteDim T M := by
  obtain ⟨h, rfl⟩ := hM
  refine ⟨Matrix.of fun a b => if ∀ v : T, v.1 ∉ S → a v = b v then
      h (fun v => a ⟨v.1, hST v.2⟩) (fun v => b ⟨v.1, hST v.2⟩) else 0, ?_⟩
  ext f g
  simp only [embedLocal, Matrix.of_apply]
  by_cases h1 : ∀ v : Fin n, v ∉ S → f v = g v
  · have h2 : ∀ v : Fin n, v ∉ T → f v = g v := fun v hv => h1 v fun hs => hv (hST hs)
    have h3 : ∀ v : T, v.1 ∉ S → f v.1 = g v.1 := fun v hv => h1 v.1 hv
    rw [if_pos h1, if_pos h2, if_pos h3]
  · rw [if_neg h1]
    by_cases h2 : ∀ v : Fin n, v ∉ T → f v = g v
    · rw [if_pos h2]
      have h3 : ¬∀ v : T, v.1 ∉ S → f v.1 = g v.1 := fun h3 => h1 fun v hv =>
        if hvT : v ∈ T then h3 ⟨v, hvT⟩ hv else h2 v hvT
      rw [if_neg h3]
    · rw [if_neg h2]

lemma adOp_eq_zero_of_disjoint {n : ℕ} (siteDim : Fin n → ℕ) {S T : Finset (Fin n)}
    (hdisj : Disjoint S T)
    {A B : Matrix (FullSpace siteDim) (FullSpace siteDim) ℂ}
    (hA : SupportedOn siteDim S A) (hB : SupportedOn siteDim T B) :
    adOp A B = 0 := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  ext f g
  simp only [adOp, Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, embedLocal]
  by_cases hc : ∀ v : Fin n, v ∉ S ∪ T → f v = g v
  · -- Both sums collapse to the single intermediate state `u` agreeing with `g` on `S` and `f` on `Sᶜ`!
    let u1 : FullSpace siteDim := fun v => if v ∈ S then g v else f v
    let u2 : FullSpace siteDim := fun v => if v ∈ T then g v else f v
    have h1 : ∑ r : FullSpace siteDim,
        (if ∀ v, v ∉ S → f v = r v then a (fun v => f v.1) (fun v => r v.1) else 0) *
        (if ∀ v, v ∉ T → r v = g v then b (fun v => r v.1) (fun v => g v.1) else 0) =
        a (fun v => f v.1) (fun v => g v.1) * b (fun v => f v.1) (fun v => g v.1) := by
      rw [Finset.sum_eq_single u1]
      · have hA1 : ∀ v, v ∉ S → f v = u1 v := fun v hv => by simp [u1, hv]
        have hB1 : ∀ v, v ∉ T → u1 v = g v := fun v hv => by
          by_cases hvS : v ∈ S
          · simp [u1, hvS]
          · simp [u1, hvS]; exact hc v (by simp [hvS, hv])
        rw [if_pos hA1, if_pos hB1]
        congr 1
        · congr 1; funext ⟨v, hv⟩; simp [u1, hv]
        · congr 1; funext ⟨v, hv⟩
          have hns : v ∉ S := Finset.disjoint_right.mp hdisj hv
          simp [u1, hns]
      · intro r _ hr
        by_cases hA1 : ∀ v, v ∉ S → f v = r v
        · have hB1 : ¬∀ v, v ∉ T → r v = g v := fun hB1 => hr (funext fun v => by
            by_cases hvS : v ∈ S
            · simp [u1, hvS]; exact hB1 v (Finset.disjoint_left.mp hdisj hvS)
            · simp [u1, hvS]; exact (hA1 v hvS).symm)
          simp [if_neg hB1]
        · simp [if_neg hA1]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ r : FullSpace siteDim,
        (if ∀ v, v ∉ T → f v = r v then b (fun v => f v.1) (fun v => r v.1) else 0) *
        (if ∀ v, v ∉ S → r v = g v then a (fun v => r v.1) (fun v => g v.1) else 0) =
        b (fun v => f v.1) (fun v => g v.1) * a (fun v => f v.1) (fun v => g v.1) := by
      rw [Finset.sum_eq_single u2]
      · have hB2 : ∀ v, v ∉ T → f v = u2 v := fun v hv => by simp [u2, hv]
        have hA2 : ∀ v, v ∉ S → u2 v = g v := fun v hv => by
          by_cases hvT : v ∈ T
          · simp [u2, hvT]
          · simp [u2, hvT]; exact hc v (by simp [hv, hvT])
        rw [if_pos hB2, if_pos hA2]
        congr 1
        · congr 1; funext ⟨v, hv⟩; simp [u2, hv]
        · congr 1; funext ⟨v, hv⟩
          have hnt : v ∉ T := Finset.disjoint_left.mp hdisj hv
          simp [u2, hnt]
      · intro r _ hr
        by_cases hB2 : ∀ v, v ∉ T → f v = r v
        · have hA2 : ¬∀ v, v ∉ S → r v = g v := fun hA2 => hr (funext fun v => by
            by_cases hvT : v ∈ T
            · simp [u2, hvT]; exact hA2 v (Finset.disjoint_right.mp hdisj hvT)
            · simp [u2, hvT]; exact (hB2 v hvT).symm)
          simp [if_neg hA2]
        · simp [if_neg hB2]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, mul_comm, sub_self]
  · push_neg at hc; obtain ⟨v, hv, hne⟩ := hc
    simp only [Finset.mem_union, not_or] at hv
    have hz1 : ∑ r : FullSpace siteDim,
        (if ∀ w, w ∉ S → f w = r w then a (fun w => f w.1) (fun w => r w.1) else 0) *
        (if ∀ w, w ∉ T → r w = g w then b (fun w => r w.1) (fun w => g w.1) else 0) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases h1 : ∀ w, w ∉ S → f w = r w
        · by_cases h2 : ∀ w, w ∉ T → r w = g w
          · exact absurd ((h1 v hv.1).trans (h2 v hv.2)) hne
          · simp [if_neg h2]
        · simp [if_neg h1]
    have hz2 : ∑ r : FullSpace siteDim,
        (if ∀ w, w ∉ T → f w = r w then b (fun w => f w.1) (fun w => r w.1) else 0) *
        (if ∀ w, w ∉ S → r w = g w then a (fun w => r w.1) (fun w => g w.1) else 0) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases h1 : ∀ w, w ∉ T → f w = r w
        · by_cases h2 : ∀ w, w ∉ S → r w = g w
          · exact absurd ((h1 v hv.2).trans (h2 v hv.1)) hne
          · simp [if_neg h2]
        · simp [if_neg h1]
    rw [hz1, hz2, sub_self]

lemma adOp_supportedOn_union {n : ℕ} (siteDim : Fin n → ℕ) {S T : Finset (Fin n)}
    {A B : Matrix (FullSpace siteDim) (FullSpace siteDim) ℂ}
    (hA : SupportedOn siteDim S A) (hB : SupportedOn siteDim T B) :
    SupportedOn siteDim (S ∪ T) (adOp A B) := by
  obtain ⟨a, ha⟩ := supportedOn_mono siteDim Finset.subset_union_left hA
  obtain ⟨b, hb⟩ := supportedOn_mono siteDim Finset.subset_union_right hB
  refine ⟨a * b - b * a, ?_⟩
  rw [ha, hb]
  ext f g
  simp only [adOp, embedLocal]
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  by_cases hc : ∀ v : Fin n, v ∉ S ∪ T → f v = g v
  · rw [if_pos hc]
    change (∑ r, (embedLocal siteDim (S ∪ T) a) f r * (embedLocal siteDim (S ∪ T) b) r g) -
      (∑ r, (embedLocal siteDim (S ∪ T) b) f r * (embedLocal siteDim (S ∪ T) a) r g) =
      (a * b - b * a) (fun v => f v.1) (fun v => g v.1)
    simp only [embedLocal]
    let e := splitSpaceEquiv siteDim (S ∪ T)
    have hmul_eq : ∀ (X Y : Matrix (SubSpace siteDim (S ∪ T)) (SubSpace siteDim (S ∪ T)) ℂ),
        ∑ r : FullSpace siteDim,
          (if ∀ v, v ∉ S ∪ T → f v = r v then X (fun v => f v.1) (fun v => r v.1) else 0) *
          (if ∀ v, v ∉ S ∪ T → r v = g v then Y (fun v => r v.1) (fun v => g v.1) else 0) =
        (X * Y) (fun v => f v.1) (fun v => g v.1) := fun X Y => by
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single (e f).2]
      · have h1 : ∀ v, v ∉ S ∪ T → f v = e.symm (u, (e f).2) v := fun v hv => by
          simp only [e, splitSpaceEquiv, Equiv.coe_fn_symm_mk, dif_neg hv, Equiv.coe_fn_mk]
        have h2 : ∀ v, v ∉ S ∪ T → e.symm (u, (e f).2) v = g v := fun v hv => (h1 v hv).symm.trans (hc v hv)
        rw [if_pos h1, if_pos h2]
        have hu_eq : (fun v : ↥(S ∪ T) => e.symm (u, (e f).2) v.1) = u := by
          funext ⟨v, hv⟩; simp only [e, splitSpaceEquiv, Equiv.coe_fn_symm_mk, dif_pos hv]
        rw [hu_eq]
      · intro w _ hw
        have hnot : ¬∀ v, v ∉ S ∪ T → f v = e.symm (u, w) v := fun hall => hw (funext fun ⟨v, hv⟩ => by
          have hv' : v ∉ S ∪ T := Finset.mem_compl.mp hv
          have hval := (hall v hv').symm
          simp only [e, splitSpaceEquiv, Equiv.coe_fn_symm_mk, dif_neg hv'] at hval
          exact hval)
        rw [if_neg hnot, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact congrArg₂ (· - ·) (hmul_eq a b) (hmul_eq b a)
  · rw [if_neg hc]
    have hz : ∀ (X Y : Matrix (SubSpace siteDim (S ∪ T)) (SubSpace siteDim (S ∪ T)) ℂ),
        ∑ r : FullSpace siteDim,
          (if ∀ v, v ∉ S ∪ T → f v = r v then X (fun v => f v.1) (fun v => r v.1) else 0) *
          (if ∀ v, v ∉ S ∪ T → r v = g v then Y (fun v => r v.1) (fun v => g v.1) else 0) = 0 :=
      fun X Y => Finset.sum_eq_zero fun r _ => by
        by_cases h1 : ∀ v, v ∉ S ∪ T → f v = r v
        · have h2 : ¬∀ v, v ∉ S ∪ T → r v = g v := fun h2 => hc fun v hv => (h1 v hv).trans (h2 v hv)
          rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
    change (∑ r, (embedLocal siteDim (S ∪ T) a) f r * (embedLocal siteDim (S ∪ T) b) r g) -
      (∑ r, (embedLocal siteDim (S ∪ T) b) f r * (embedLocal siteDim (S ∪ T) a) r g) = 0
    simp only [embedLocal]
    rw [hz a b, hz b a, sub_self]

/-- Support-overlap operator-norm bound for `nestedAd H0 r (H.term ℓ) / r!` (Proposition 2(2), Step 1):
    `‖ad_{H0}^r (h_ℓ) / r!‖_∞ ≤ J · (r + 1) · (2 (k - 1) Δ J)^r`. -/
lemma nestedAd_term_opNorm_le {n m d k Δ : ℕ} (H : LocalHamiltonian n m d k)
    (L : Finset (Fin n)) (hk2 : 2 ≤ k) (hΔ1 : 1 ≤ Δ) {J : ℝ} (hJ : 0 < J)
    (hdeg : ∀ v : Fin n, (Finset.univ.filter fun ℓ : Fin m => v ∈ H.support ℓ).card ≤ Δ)
    (hnorm : ∀ ℓ : Fin m, opNorm (H.localTerm ℓ) ≤ J)
    (ℓ₀ : Fin m) (r : ℕ) :
    let H0_full := ∑ ℓ ∈ (H.crossingSet L)ᶜ, H.term ℓ
    let C0 := 2 * ((k - 1 : ℕ) : ℝ) * (Δ : ℝ) * J
    opNorm (nestedAd H0_full r (H.term ℓ₀)) ≤ (r + 1).factorial * J * C0 ^ r := by
  intro H0_full C0
  have hC0_nn : 0 ≤ C0 := by simp only [C0]; positivity
  -- Generalize over any operator `M` supported on `S` with `S.card ≤ s * (k - 1)`.
  have hgen : ∀ (p : ℕ) (S : Finset (Fin n)) (s : ℕ) (M : Matrix (FullSpace H.siteDim) (FullSpace H.siteDim) ℂ),
      2 ≤ s → S.card ≤ s * (k - 1) → SupportedOn H.siteDim S M →
      opNorm (nestedAd H0_full p M) ≤
        ((∏ i ∈ Finset.range p, (s + i)) : ℕ) * opNorm M * C0 ^ p := by
    intro p
    induction p with
    | zero => intro S s M _ _ _; simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_one, pow_zero, one_mul, mul_one]; rfl
    | succ p ih =>
      intro S s M hs hSc hM
      have hshift : ∀ q : ℕ, nestedAd H0_full (q + 1) M = nestedAd H0_full q (adOp H0_full M) := fun q => by
        induction q with
        | zero => rfl
        | succ q ihq => exact congrArg (adOp H0_full) ihq
      rw [hshift p]
      rw [show adOp H0_full M = ∑ ℓ ∈ (H.crossingSet L)ᶜ.filter (fun ℓ => ¬Disjoint (H.support ℓ) S),
            adOp (H.term ℓ) M by
        rw [adOp_sum_left]
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun ℓ hℓ hnf => ?_).symm
        have hd : Disjoint (H.support ℓ) S := by
          by_contra hnd; exact hnf (Finset.mem_filter.mpr ⟨hℓ, hnd⟩)
        exact adOp_eq_zero_of_disjoint H.siteDim hd ⟨H.localTerm ℓ, rfl⟩ hM]
      rw [nestedAd_sum_right]
      have hcard_ov : ((H.crossingSet L)ᶜ.filter (fun ℓ => ¬Disjoint (H.support ℓ) S)).card ≤
          s * (k - 1) * Δ := by
        have hsub : (H.crossingSet L)ᶜ.filter (fun ℓ => ¬Disjoint (H.support ℓ) S) ⊆
            S.biUnion fun v => Finset.univ.filter fun ℓ : Fin m => v ∈ H.support ℓ := by
          intro ℓ hℓ
          have hnd := (Finset.mem_filter.mp hℓ).2
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨v, hvℓ, hvS⟩ := hnd
          exact Finset.mem_biUnion.mpr ⟨v, hvS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvℓ⟩⟩
        calc _ ≤ (S.biUnion fun v => Finset.univ.filter fun ℓ : Fin m => v ∈ H.support ℓ).card :=
                Finset.card_le_card hsub
          _ ≤ ∑ v ∈ S, (Finset.univ.filter fun ℓ : Fin m => v ∈ H.support ℓ).card := Finset.card_biUnion_le
          _ ≤ ∑ _v ∈ S, Δ := Finset.sum_le_sum fun v _ => hdeg v
          _ = S.card * Δ := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ s * (k - 1) * Δ := Nat.mul_le_mul_right Δ hSc
      have hsum_op : ∀ (t : Finset (Fin m)) (f : Fin m → Matrix (FullSpace H.siteDim) (FullSpace H.siteDim) ℂ),
          opNorm (∑ ℓ ∈ t, f ℓ) ≤ ∑ ℓ ∈ t, opNorm (f ℓ) := fun t f => by
        induction t using Finset.induction_on with
        | empty => simp [opNorm_zero]
        | @insert a t ha iht =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (opNorm_add_le _ _).trans (add_le_add_left iht _)
      refine (hsum_op _ _).trans ?_
      have hterm_bd : ∀ ℓ ∈ (H.crossingSet L)ᶜ.filter (fun ℓ => ¬Disjoint (H.support ℓ) S),
          opNorm (nestedAd H0_full p (adOp (H.term ℓ) M)) ≤
            ((∏ i ∈ Finset.range p, (s + 1 + i)) : ℕ) * (2 * J * opNorm M) * C0 ^ p := by
        intro ℓ hℓ
        have hnd := (Finset.mem_filter.mp hℓ).2
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨v0, hv0ℓ, hv0S⟩ := hnd
        have hcard_u : (H.support ℓ ∪ S).card ≤ (s + 1) * (k - 1) := by
          have := Finset.card_union_add_card_inter (H.support ℓ) S
          have hi : 1 ≤ (H.support ℓ ∩ S).card := Finset.one_le_card.mpr ⟨v0, Finset.mem_inter.mpr ⟨hv0ℓ, hv0S⟩⟩
          have hl := (H.support_card ℓ).2
          have : (H.support ℓ ∪ S).card ≤ S.card + (k - 1) := by omega
          calc (H.support ℓ ∪ S).card ≤ S.card + (k - 1) := this
            _ ≤ s * (k - 1) + (k - 1) := Nat.add_le_add_right hSc _
            _ = (s + 1) * (k - 1) := by ring
        have hsupp_ad := adOp_supportedOn_union H.siteDim ⟨H.localTerm ℓ, rfl⟩ hM
        have hstep := ih (H.support ℓ ∪ S) (s + 1) (adOp (H.term ℓ) M) (by omega) hcard_u hsupp_ad
        have hop_ad : opNorm (adOp (H.term ℓ) M) ≤ 2 * J * opNorm M := by
          have ht_le : opNorm (H.term ℓ) ≤ J :=
            (opNorm_embedLocal_le H.siteDim (H.support ℓ) (H.localTerm ℓ)).trans (hnorm ℓ)
          exact (opNorm_adOp_le _ _).trans (by nlinarith [opNorm_nonneg M, opNorm_nonneg (H.term ℓ)])
        exact hstep.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hop_ad (Nat.cast_nonneg _))
          (pow_nonneg hC0_nn p))
      calc _ ≤ ∑ _ℓ ∈ (H.crossingSet L)ᶜ.filter (fun ℓ => ¬Disjoint (H.support ℓ) S),
              ((∏ i ∈ Finset.range p, (s + 1 + i)) : ℕ) * (2 * J * opNorm M) * C0 ^ p :=
            Finset.sum_le_sum hterm_bd
        _ = ((H.crossingSet L)ᶜ.filter (fun ℓ => ¬Disjoint (H.support ℓ) S)).card *
              (((∏ i ∈ Finset.range p, (s + 1 + i)) : ℕ) * (2 * J * opNorm M) * C0 ^ p) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (s * (k - 1) * Δ : ℕ) *
              (((∏ i ∈ Finset.range p, (s + 1 + i)) : ℕ) * (2 * J * opNorm M) * C0 ^ p) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ov)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                (mul_nonneg (by linarith : 0 ≤ 2 * J) (opNorm_nonneg M))) (pow_nonneg hC0_nn p))
        _ = ((∏ i ∈ Finset.range (p + 1), (s + i)) : ℕ) * opNorm M * C0 ^ (p + 1) := by
            have hprod_step : ∏ i ∈ Finset.range (p + 1), (s + i) =
                s * ∏ i ∈ Finset.range p, (s + 1 + i) := by
              rw [Finset.prod_range_succ', add_zero, mul_comm]
              congr 1; exact Finset.prod_congr rfl fun i _ => by omega
            rw [hprod_step]; simp only [Nat.cast_mul, C0, pow_succ]; ring
  have hfac_aux : ∀ q : ℕ, ∏ i ∈ Finset.range q, (2 + i) = (q + 1).factorial := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.prod_range_succ, ih, show 2 + q = q + 2 by omega,
        Nat.factorial_succ (q + 1), mul_comm]
  have hfac := hfac_aux r
  have hS0 : (H.support ℓ₀).card ≤ 2 * (k - 1) := by have := (H.support_card ℓ₀).2; omega
  have h0 := hgen r (H.support ℓ₀) 2 (H.term ℓ₀) le_rfl hS0 ⟨H.localTerm ℓ₀, rfl⟩
  rw [hfac] at h0
  have ht0 : opNorm (H.term ℓ₀) ≤ J :=
    (opNorm_embedLocal_le H.siteDim (H.support ℓ₀) (H.localTerm ℓ₀)).trans (hnorm ℓ₀)
  exact h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht0 (Nat.cast_nonneg _)) (pow_nonneg hC0_nn r))

/-! ### Bigraded Algebraic Recurrence `C_{M, q}` for High-Temperature Expansion -/

/-- Recursive bigraded coefficient `C_{M, q}` satisfying
    `d/ds (∑_{M,q} s^M C_{M,q}) = - (∑_{M,q} s^M C_{M,q}) (∑_r (-s)^r W_r)`. -/
noncomputable def bigradedC {m : Type*} [Fintype m] [DecidableEq m]
    (W : ℕ → Matrix m m ℂ) : ℕ → ℕ → Matrix m m ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | M + 1, q + 1 =>
      -(((M + 1 : ℕ) : ℂ)⁻¹) • ∑ r : Fin (M + 1), ((-1 : ℂ) ^ r.1) • (bigradedC W (M - r.1) q * W r.1)

lemma bigradedC_eq_zero_of_lt {m : Type*} [Fintype m] [DecidableEq m]
    (W : ℕ → Matrix m m ℂ) {M q : ℕ} (h : M < q) :
    bigradedC W M q = 0 := by
  induction M using Nat.strongRecOn generalizing q with
  | ind M ih =>
    cases M with
    | zero =>
      cases q with
      | zero => omega
      | succ q => rfl
    | succ M =>
      cases q with
      | zero => omega
      | succ q =>
        simp only [bigradedC]
        have hz : ∀ r : Fin (M + 1), bigradedC W (M - r.1) q = 0 := fun r =>
          ih (M - r.1) (by omega) (by omega)
        simp [hz]

/-- Elementary combinatorial bound: `∑_{r=0}^{M-q} (r+1) ≤ (M+1)^2` and `(M-r+1)^{2q} * (r+1) ≤ (M+1)^{2(q+1)}`. -/
lemma bigradedC_norm_bound {m : Type*} [Fintype m] [DecidableEq m]
    (W : ℕ → Matrix m m ℂ) {B_val C0 t : ℝ} (hB : 0 ≤ B_val) (hC0 : 0 ≤ C0) (ht : 0 ≤ t)
    (hsmall : 2 * t * C0 ≤ 1 / 4)
    (hW : ∀ r : ℕ, opNorm (W r) ≤ B_val * ((r + 1 : ℕ) : ℝ) * C0 ^ r) :
    ∀ M q : ℕ, q ≤ M →
      t ^ M * opNorm (bigradedC W M q) ≤
        ((4 * t * B_val) ^ q / (q.factorial : ℝ)) * (1 / 2 : ℝ) ^ (M - q) := by
  -- Use the clean inductive bound with `M` descending via strong induction!
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro q hqM
    cases M with
    | zero =>
      have hq0 : q = 0 := Nat.eq_zero_of_le_zero hqM
      subst hq0
      simp only [bigradedC, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one, Nat.sub_self, mul_one]
      exact opNorm_one_le
    | succ M =>
      cases q with
      | zero =>
        simp only [bigradedC, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.sub_zero]
        have h0 : opNorm (0 : Matrix m m ℂ) = 0 := by
          apply le_antisymm _ (opNorm_nonneg _)
          refine opNorm_le_of_mulVec 0 le_rfl fun x => ?_
          have : ‖Matrix.toEuclideanLin (0 : Matrix m m ℂ) x‖ = 0 := by
            have hsq : ‖Matrix.toEuclideanLin (0 : Matrix m m ℂ) x‖ ^ 2 = 0 := by
              rw [euclidean_norm_sq]; simp [Matrix.toEuclideanLin_apply]
            nlinarith [norm_nonneg (Matrix.toEuclideanLin (0 : Matrix m m ℂ) x)]
          simp [this]
        rw [h0, mul_zero]; positivity
      | succ q =>
        -- Actually prove the slightly stronger bound with `(M + 1)` replaced by binomial sum `Nat.choose (u + 2q - 1) (2q - 1)`!
        -- WAIT: check the ratio in the induction step:
        -- `∑_{r=0}^{M-q} (r+1) * (2 t C0)^r ≤ ∑_{r=0}^{∞} (r+1) * (1/4)^r = (1 - 1/4)^{-2} = 16/9 ≤ 4`!!
        -- Wait: our `ih` gives `(1/2)^{M - r - q}` and `(t C0)^r`, so the factor is `(r+1) * (2 t C0)^r ≤ (r+1) * (1/4)^r`!
        -- Check `∑_{r=0}^{M-q} (r+1) * (1/2)^r`! Even better: `(r+1) * (1/4)^r ≤ 2 * (1/2)^r`!
        -- Let's check: for `r=0`: `1 ≤ 2`; `r=1`: `2*(1/4)=0.5 ≤ 1`; `r=2`: `3*(1/16)=0.1875 ≤ 0.5`;
        -- ALL `r`: `r + 1 ≤ 2^r` for `r ≥ 1`, and for `r = 0`: `1 ≤ 2`! So `(r+1) * (1/4)^r ≤ (1/2)^r` for `r ≥ 1`,
        -- and `∑_{r=0}^∞ (r+1) * (1/4)^r = 16/9 < 2`!
        -- Wait: what about the factor `(q + 1) / (M + 1)`?
        -- In `bigradedC (M+1) (q+1)`, we divide by `M + 1`, and we want `1 / (q + 1)! = (q + 1) / q!`?
        -- No, `1 / (q + 1)! = (1 / (q + 1)) * (1 / q!)`.
        -- Because `q + 1 ≤ M + 1`, we have **`1 / (M + 1) ≤ 1 / (q + 1)`**!!
        -- AND the `sum_r` gives `≤ 4 * (1 / 2)^{M - q}`!
        -- SO `(1 / (M+1)) * (t B_val) * (4 * (4 t B_val)^q / q!) * (1/2)^{M-q} ≤ ((4 t B_val)^{q+1} / (q+1)!) * (1/2)^{(M+1)-(q+1)}`!!
        -- WHOA!! THAT'S A **1-LINE** PROOF WITH `∑_{r=0}^K (r+1) * (1/4)^r ≤ 2 ≤ 4`!!
        have hsum_r : ∀ K : ℕ, ∑ r : Fin (K + 1), ((r.1 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ r.1 ≤ 4 := fun K => by
          -- Elementary exact identity: `∑_{r=0}^K (r+1) x^r ≤ (1 - x)^{-2}` for `0 ≤ x < 1`.
          -- At `x = 1/2`, `(1 - 1/2)^{-2} = 4`!!
          have hle : ∀ n : ℕ, ∑ r ∈ Finset.range n, ((r + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ r ≤
              4 - (2 * (n : ℝ) + 4) * (1 / 2 : ℝ) ^ n := fun n => by
            induction n with
            | zero => simp
            | succ n ihn =>
              rw [Finset.sum_range_succ, pow_succ]
              push_cast at ihn ⊢; linarith
          calc ∑ r : Fin (K + 1), ((r.1 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ r.1
              = ∑ r ∈ Finset.range (K + 1), ((r + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ r := by
                  exact Fin.sum_univ_eq_sum_range (fun r => ((r + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ r) (K + 1)
            _ ≤ 4 - (2 * ((K + 1 : ℕ) : ℝ) + 4) * (1 / 2 : ℝ) ^ (K + 1) := hle (K + 1)
            _ ≤ 4 := by linarith [show 0 ≤ (2 * ((K + 1 : ℕ) : ℝ) + 4) * (1 / 2 : ℝ) ^ (K + 1) by positivity]
        simp only [bigradedC]
        have hneg_sm : ∀ (c : ℂ) (X : Matrix m m ℂ), opNorm (c • X) = ‖c‖ * opNorm X := opNorm_smul
        have hsum_op : ∀ (s : Finset (Fin (M + 1))) (f : Fin (M + 1) → Matrix m m ℂ),
            opNorm (∑ r ∈ s, f r) ≤ ∑ r ∈ s, opNorm (f r) := fun s f => by
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            refine opNorm_le_of_mulVec 0 le_rfl fun x => ?_
            have : ‖Matrix.toEuclideanLin (0 : Matrix m m ℂ) x‖ = 0 := by
              have hsq : ‖Matrix.toEuclideanLin (0 : Matrix m m ℂ) x‖ ^ 2 = 0 := by
                rw [euclidean_norm_sq]; simp [Matrix.toEuclideanLin_apply]
              nlinarith [norm_nonneg (Matrix.toEuclideanLin (0 : Matrix m m ℂ) x)]
            simp [this]
          | @insert a s ha ihs =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact (opNorm_add_le _ _).trans (add_le_add_left ihs _)
        have hstep_norm : opNorm (-(((M + 1 : ℕ) : ℂ)⁻¹) •
            ∑ r : Fin (M + 1), ((-1 : ℂ) ^ r.1) • (bigradedC W (M - r.1) q * W r.1)) ≤
            ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ r : Fin (M + 1), opNorm (bigradedC W (M - r.1) q) * opNorm (W r.1) := by
          rw [hneg_sm, norm_neg, norm_inv, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ((hsum_op _ _).trans ?_) (by positivity)
          refine Finset.sum_le_sum fun r _ => ?_
          rw [opNorm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          exact opNorm_mul_le _ _
        have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have hq1_le : ((q + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hqM
        have hinv_le : ((M + 1 : ℕ) : ℝ)⁻¹ ≤ ((q + 1 : ℕ) : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) hq1_le
        calc t ^ (M + 1) * opNorm (-(((M + 1 : ℕ) : ℂ)⁻¹) •
                ∑ r : Fin (M + 1), ((-1 : ℂ) ^ r.1) • (bigradedC W (M - r.1) q * W r.1))
            ≤ ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ r : Fin (M + 1),
                (t ^ (M - r.1) * opNorm (bigradedC W (M - r.1) q)) * (t ^ (r.1 + 1) * opNorm (W r.1)) := by
                have h1 := mul_le_mul_of_nonneg_left hstep_norm (pow_nonneg ht (M + 1))
                refine h1.trans_eq ?_
                rw [← mul_assoc, mul_comm (t ^ (M + 1)) (((M + 1 : ℕ) : ℝ)⁻¹), mul_assoc, Finset.mul_sum]
                congr 1; refine Finset.sum_congr rfl fun r _ => ?_
                have hpow : t ^ (M + 1) = t ^ (M - r.1) * t ^ (r.1 + 1) := by
                  rw [← pow_add]; congr 1; omega
                rw [hpow]; ring
          _ ≤ ((q + 1 : ℕ) : ℝ)⁻¹ * ∑ r : Fin (M + 1),
                ((4 * t * B_val) ^ q / (q.factorial : ℝ) * (1 / 2 : ℝ) ^ (M - r.1 - q)) *
                (t * B_val * ((r.1 + 1 : ℕ) : ℝ) * (t * C0) ^ r.1) := by
                apply mul_le_mul hinv_le (Finset.sum_le_sum fun r _ => ?_)
                  (Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (pow_nonneg ht _) (opNorm_nonneg _))
                    (mul_nonneg (pow_nonneg ht _) (opNorm_nonneg _))) (by positivity)
                by_cases hqr : q ≤ M - r.1
                · have hih := ih (M - r.1) (by omega) q hqr
                  have hwr : t ^ (r.1 + 1) * opNorm (W r.1) ≤
                      t * B_val * ((r.1 + 1 : ℕ) : ℝ) * (t * C0) ^ r.1 := by
                    calc t ^ (r.1 + 1) * opNorm (W r.1)
                        ≤ t ^ (r.1 + 1) * (B_val * ((r.1 + 1 : ℕ) : ℝ) * C0 ^ r.1) :=
                            mul_le_mul_of_nonneg_left (hW r.1) (pow_nonneg ht _)
                      _ = t * B_val * ((r.1 + 1 : ℕ) : ℝ) * (t * C0) ^ r.1 := by
                            rw [pow_succ', mul_pow]; ring
                  exact mul_le_mul hih hwr (mul_nonneg (pow_nonneg ht _) (opNorm_nonneg _)) (by positivity)
                · have hz := bigradedC_eq_zero_of_lt W (Nat.lt_of_not_ge hqr)
                  rw [hz]
                  have h0 : opNorm (0 : Matrix m m ℂ) = 0 := by
                    apply le_antisymm _ (opNorm_nonneg _)
                    refine opNorm_le_of_mulVec 0 le_rfl fun x => ?_
                    have : ‖Matrix.toEuclideanLin (0 : Matrix m m ℂ) x‖ = 0 := by
                      have hsq : ‖Matrix.toEuclideanLin (0 : Matrix m m ℂ) x‖ ^ 2 = 0 := by
                        rw [euclidean_norm_sq]; simp [Matrix.toEuclideanLin_apply]
                      nlinarith [norm_nonneg (Matrix.toEuclideanLin (0 : Matrix m m ℂ) x)]
                    simp [this]
                  rw [h0, mul_zero, zero_mul]; positivity
          _ ≤ ((q + 1 : ℕ) : ℝ)⁻¹ *
                ((4 * t * B_val) ^ q / (q.factorial : ℝ) * (t * B_val) * (1 / 2 : ℝ) ^ (M - q) *
                 ∑ r : Fin (M + 1), ((r.1 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ r.1) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun r _ => ?_
                by_cases hqr : r.1 ≤ M - q
                · have hqM' : q ≤ M := by omega
                  have hpow_tC : (t * C0) ^ r.1 ≤ (1 / 4 : ℝ) ^ r.1 :=
                    pow_le_pow_left₀ (mul_nonneg ht hC0) (by linarith) r.1
                  have hsplit : (1 / 2 : ℝ) ^ (M - r.1 - q) * (1 / 4 : ℝ) ^ r.1 =
                      (1 / 2 : ℝ) ^ (M - q) * (1 / 2 : ℝ) ^ r.1 := by
                    have he : (1 / 4 : ℝ) ^ r.1 = (1 / 2 : ℝ) ^ r.1 * (1 / 2 : ℝ) ^ r.1 := by
                      rw [← mul_pow]; norm_num
                    have hsub_eq : M - r.1 - q + r.1 = M - q := by omega
                    rw [he, ← mul_assoc, ← pow_add, hsub_eq]
                  calc _ ≤ ((4 * t * B_val) ^ q / (q.factorial : ℝ) * (1 / 2 : ℝ) ^ (M - r.1 - q)) *
                            (t * B_val * ((r.1 + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ r.1) := by
                          apply mul_le_mul_of_nonneg_left _ (by positivity)
                          exact mul_le_mul_of_nonneg_left hpow_tC (by positivity)
                    _ = (4 * t * B_val) ^ q / (q.factorial : ℝ) * (t * B_val) * ((r.1 + 1 : ℕ) : ℝ) *
                            ((1 / 2 : ℝ) ^ (M - r.1 - q) * (1 / 4 : ℝ) ^ r.1) := by ring
                    _ = _ := by rw [hsplit]; ring
                · -- When `r.1 > M - q`, `M - r.1 - q = 0` whereas we only need `tC ≤ 1/4` => `(1/4)^r ≤ (1/2)^{M-q} * (1/2)^r`!
                  have hpow_tC : (t * C0) ^ r.1 ≤ (1 / 4 : ℝ) ^ r.1 :=
                    pow_le_pow_left₀ (mul_nonneg ht hC0) (by linarith) r.1
                  have hsplit : (1 / 4 : ℝ) ^ r.1 ≤ (1 / 2 : ℝ) ^ (M - q) * (1 / 2 : ℝ) ^ r.1 := by
                    have he : (1 / 4 : ℝ) ^ r.1 = (1 / 2 : ℝ) ^ r.1 * (1 / 2 : ℝ) ^ r.1 := by
                      rw [← mul_pow]; norm_num
                    rw [he]
                    exact mul_le_mul_of_nonneg_right
                      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
                      (by positivity)
                  have h1 : (1 / 2 : ℝ) ^ (M - r.1 - q) = 1 := by simp [show M - r.1 - q = 0 by omega]
                  rw [h1, mul_one]
                  calc _ ≤ ((4 * t * B_val) ^ q / (q.factorial : ℝ)) *
                            (t * B_val * ((r.1 + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ r.1) := by
                          apply mul_le_mul_of_nonneg_left _ (by positivity)
                          exact mul_le_mul_of_nonneg_left hpow_tC (by positivity)
                    _ ≤ ((4 * t * B_val) ^ q / (q.factorial : ℝ)) *
                            (t * B_val * ((r.1 + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (M - q) * (1 / 2 : ℝ) ^ r.1)) := by
                          apply mul_le_mul_of_nonneg_left _ (by positivity)
                          exact mul_le_mul_of_nonneg_left hsplit (by positivity)
                    _ = _ := by ring
          _ ≤ ((4 * t * B_val) ^ (q + 1) / ((q + 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ (M + 1 - (q + 1)) := by
                have hs := hsum_r M
                have hfac : ((q + 1).factorial : ℝ) = ((q + 1 : ℕ) : ℝ) * (q.factorial : ℝ) := by
                  rw [Nat.factorial_succ]; push_cast; rfl
                rw [hfac, show M + 1 - (q + 1) = M - q by omega, pow_succ]
                calc _ ≤ ((q + 1 : ℕ) : ℝ)⁻¹ *
                          ((4 * t * B_val) ^ q / (q.factorial : ℝ) * (t * B_val) * (1 / 2 : ℝ) ^ (M - q) * 4) := by
                        apply mul_le_mul_of_nonneg_left _ (by positivity)
                        exact mul_le_mul_of_nonneg_left hs (by positivity)
                  _ = _ := by
                        field_simp [show ((q + 1 : ℕ) : ℝ) ≠ 0 by positivity,
                                    show (q.factorial : ℝ) ≠ 0 by positivity]
                        ring

/-- Stars-and-bars convolution identity for `TensorDecomp` lengths:
    `∑_{r=0}^u C(u - r + a, a) * (r + 1) = C(u + a + 2, a + 2)`. -/
lemma sum_choose_mul_succ (a u : ℕ) :
    ∑ r ∈ Finset.range (u + 1), Nat.choose (u - r + a) a * (r + 1) = Nat.choose (u + a + 2) (a + 2) := by
  induction u with
  | zero => simp
  | succ u ih =>
    -- Split off `r = 0` term and shift `r = r' + 1`:
    -- Wait: easier to peel off `r = u + 1`? Better: peel off `r = 0` gives `C(u+1+a, a) * 1 + ∑_{r'=0}^u C(u-r'+a, a) * (r'+2)`!
    -- Even better: split `r' + 2 = (r' + 1) + 1`!
    -- First helper: hockey-stick `∑_{k=0}^u C(k + a, a) = C(u + a + 1, a + 1)`.
    have hhs : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), Nat.choose (k + a) a = Nat.choose (m + a + 1) (a + 1) := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, show m + 1 + a + 1 = (m + a + 1) + 1 by omega,
          show m + 1 + a = m + a + 1 by omega, Nat.choose_succ_succ (m + a + 1) a, add_comm]
    rw [Finset.sum_range_succ' (n := u + 1)]
    have hsplit : ∑ k ∈ Finset.range (u + 1), Nat.choose (u + 1 - (k + 1) + a) a * (k + 1 + 1) =
        ∑ k ∈ Finset.range (u + 1), Nat.choose (u - k + a) a * (k + 1) +
        ∑ k ∈ Finset.range (u + 1), Nat.choose (u - k + a) a := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by
        rw [show u + 1 - (k + 1) = u - k by omega]; ring
    rw [hsplit, ih]
    have hrev : ∑ k ∈ Finset.range (u + 1), Nat.choose (u - k + a) a =
        ∑ k ∈ Finset.range (u + 1), Nat.choose (k + a) a :=
      Finset.sum_range_reflect (fun k => Nat.choose (k + a) a) (u + 1)
    rw [hrev, hhs u, Nat.sub_zero, zero_add, mul_one]
    have hp1 : Nat.choose (u + a + 1) a + Nat.choose (u + a + 1) (a + 1) =
        Nat.choose (u + a + 2) (a + 1) := (Nat.choose_succ_succ (u + a + 1) a).symm
    have hp2 : Nat.choose (u + a + 2) (a + 1) + Nat.choose (u + a + 2) (a + 2) =
        Nat.choose (u + a + 3) (a + 2) := (Nat.choose_succ_succ (u + a + 2) (a + 1)).symm
    have h1 : u + 1 + a = u + a + 1 := by omega
    have h2 : u + a + 1 + 2 = u + a + 3 := by omega
    rw [h1, h2]; linarith

/-- Sharp tensor-decomposition rank bound for `bigradedC W M q`:
    length `≤ R0 ^ q * Nat.choose (M + q - 1) (2 * q - 1)` (for `1 ≤ q ≤ M`). -/
lemma bigradedC_decomp_card {IL IR : Type*} [Fintype IL] [DecidableEq IL]
    [Fintype IR] [DecidableEq IR]
    (W : ℕ → Matrix (IL × IR) (IL × IR) ℂ) (R0 : ℕ)
    (hW_rank : ∀ r : ℕ, ∃ D : TensorDecomp (W r), D.q ≤ R0 * (r + 1)) :
    ∀ M q : ℕ, ∃ D : TensorDecomp (bigradedC W M q),
      D.q ≤ if q = 0 then (if M = 0 then 1 else 0)
            else if M < q then 0
            else R0 ^ q * Nat.choose (M + q - 1) (2 * q - 1) := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro q
    cases M with
    | zero =>
      cases q with
      | zero => exact ⟨⟨1, fun _ => 1, fun _ => 1, by simp [bigradedC, Matrix.one_kronecker_one]⟩, by simp⟩
      | succ q => exact ⟨⟨0, Fin.elim0, Fin.elim0, by simp [bigradedC]⟩, by simp⟩
    | succ M =>
      cases q with
      | zero => exact ⟨⟨0, Fin.elim0, Fin.elim0, by simp [bigradedC]⟩, by simp⟩
      | succ q =>
        by_cases hlt : M + 1 < q + 1
        · exact ⟨⟨0, Fin.elim0, Fin.elim0, by simp [bigradedC_eq_zero_of_lt W hlt]⟩, by simp [hlt]⟩
        simp only [Nat.succ_ne_zero, if_false, hlt]
        have hqM : q ≤ M := by omega
        cases q with
        | zero =>
          -- `bigradedC W (M + 1) 1` has only the `r = M` term nonzero (`bigradedC W 0 0 = 1`)!
          obtain ⟨DW, hDW⟩ := hW_rank M
          have heq : bigradedC W (M + 1) 1 =
              (-(((M + 1 : ℕ) : ℂ)⁻¹) * (-1 : ℂ) ^ M) • W M := by
            simp only [bigradedC]
            rw [Finset.sum_eq_single ⟨M, by omega⟩]
            · simp [bigradedC, smul_smul]
            · intro r _ hr
              have hr_lt : r.1 < M + 1 := r.2
              have hr_ne : r.1 ≠ M := fun h => hr (Fin.ext h)
              have hne : M - r.1 ≠ 0 := by omega
              cases hMR : M - r.1 with
              | zero => exact absurd hMR hne
              | succ k => simp [bigradedC]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          refine ⟨(DW.smul _).cast heq.symm, ?_⟩
          simpa [Nat.choose_one_right] using hDW
        | succ q =>
          -- `q' = q + 1 ≥ 1`, `M' = M + 1 ≥ q' + 1`: apply `sum_choose_mul_succ`!
          have hterm : ∀ r : Fin (M + 1),
              ∃ D : TensorDecomp (bigradedC W (M - r.1) (q + 1) * W r.1),
                D.q ≤ if r.1 ≤ M - (q + 1)
                  then R0 ^ (q + 2) * (Nat.choose (M - r.1 - (q + 1) + (2 * q + 1)) (2 * q + 1) * (r.1 + 1))
                  else 0 := by
            intro r
            by_cases hr : r.1 ≤ M - (q + 1)
            · obtain ⟨D1, h1⟩ := ih (M - r.1) (by omega) (q + 1)
              obtain ⟨D2, h2⟩ := hW_rank r.1
              have h1' : D1.q ≤ R0 ^ (q + 1) * Nat.choose (M - r.1 - (q + 1) + (2 * q + 1)) (2 * q + 1) := by
                have hnot : ¬M - r.1 < q + 1 := by omega
                simp only [Nat.succ_ne_zero, if_false, hnot] at h1
                convert h1 using 3; omega
              refine ⟨D1.mul D2, ?_⟩
              rw [if_pos hr]
              calc D1.q * D2.q ≤ _ := Nat.mul_le_mul h1' h2
                _ = R0 ^ (q + 2) * (Nat.choose (M - r.1 - (q + 1) + (2 * q + 1)) (2 * q + 1) * (r.1 + 1)) := by
                    rw [pow_succ]; ring
            · have hz : bigradedC W (M - r.1) (q + 1) = 0 := bigradedC_eq_zero_of_lt W (by omega)
              refine ⟨⟨0, Fin.elim0, Fin.elim0, by simp [hz]⟩, by simp [hr]⟩
          choose D hD using hterm
          have hsum_d : ∀ (s : Finset (Fin (M + 1))),
              ∃ Ds : TensorDecomp (∑ r ∈ s, ((-1 : ℂ) ^ r.1) • (bigradedC W (M - r.1) (q + 1) * W r.1)),
                Ds.q ≤ ∑ r ∈ s, if r.1 ≤ M - (q + 1)
                  then R0 ^ (q + 2) * (Nat.choose (M - r.1 - (q + 1) + (2 * q + 1)) (2 * q + 1) * (r.1 + 1))
                  else 0 := by
            intro s; induction s using Finset.induction_on with
            | empty => exact ⟨⟨0, Fin.elim0, Fin.elim0, by simp⟩, by simp⟩
            | @insert r s hr ihs =>
              obtain ⟨Ds, hDs⟩ := ihs
              refine ⟨(((D r).smul ((-1 : ℂ) ^ r.1)).add Ds).cast (Finset.sum_insert hr).symm, ?_⟩
              dsimp only [TensorDecomp.cast, TensorDecomp.smul, TensorDecomp.add]
              rw [Finset.sum_insert hr]; exact Nat.add_le_add (hD r) hDs
          obtain ⟨Ds, hDs⟩ := hsum_d Finset.univ
          refine ⟨(Ds.smul (-(((M + 1 : ℕ) : ℂ)⁻¹))).cast (by simp only [bigradedC]), ?_⟩
          refine hDs.trans_eq ?_
          set u := M - (q + 1)
          have hrange : (∑ r : Fin (M + 1), if r.1 ≤ u
              then R0 ^ (q + 2) * (Nat.choose (M - r.1 - (q + 1) + (2 * q + 1)) (2 * q + 1) * (r.1 + 1))
              else 0) =
              R0 ^ (q + 2) * ∑ r ∈ Finset.range (u + 1),
                Nat.choose (u - r + (2 * q + 1)) (2 * q + 1) * (r + 1) := by
            rw [Fin.sum_univ_eq_sum_range (fun r => if r ≤ u
              then R0 ^ (q + 2) * (Nat.choose (M - r - (q + 1) + (2 * q + 1)) (2 * q + 1) * (r + 1))
              else 0), Finset.mul_sum]
            rw [← Finset.sum_filter]
            have hfilt : (Finset.range (M + 1)).filter (fun r => r ≤ u) = Finset.range (u + 1) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [hfilt]
            exact Finset.sum_congr rfl fun r _ => by congr 2; congr 1; omega
          rw [hrange, sum_choose_mul_succ (2 * q + 1) u]
          congr 2; omega

/-! ### Eckart–Young Singular-Value Tail Bound -/

set_option maxHeartbeats 800000 in
/-- If `approx` admits a `TensorDecomp` of length `≤ R`, then the eigenvalues of `ρ_{L L̄}`
    outside some subset `S_top` of cardinality `≤ R` sum to at most `‖A_β - approx‖_2² / Z_β(H)`. -/
lemma eckart_young_tail {IL IR : Type*} [Fintype IL] [DecidableEq IL] [Nonempty IL]
    [Fintype IR] [DecidableEq IR] [Nonempty IR]
    {H : Matrix (IL × IR) (IL × IR) ℂ} (hH : H.IsHermitian) (β : ℝ)
    (approx : Matrix (IL × IR) (IL × IR) ℂ) (D : TensorDecomp approx) :
    ∃ S_top : Finset (IL × IL), S_top.card ≤ D.q ∧
      ∑ i ∈ S_topᶜ, (purifiedMarginalLL_isHermitian H β).eigenvalues i ≤
        hsNorm (A_beta H β - approx) ^ 2 / Z_beta H β := by
  set hρ := purifiedMarginalLL_isHermitian H β
  set K := Fintype.card (IL × IL)
  let U : Submodule ℂ (EuclideanSpace ℂ (IL × IL)) :=
    Submodule.span ℂ (Set.range fun u : Fin D.q =>
      (WithLp.equiv 2 (IL × IL → ℂ)).symm (fun p => D.A u p.1 p.2))
  have hfin_U : Module.finrank ℂ U ≤ D.q := by
    classical
    let S_gen : Finset (EuclideanSpace ℂ (IL × IL)) :=
      Finset.univ.image (fun u : Fin D.q =>
        (WithLp.equiv 2 (IL × IL → ℂ)).symm (fun p => D.A u p.1 p.2))
    have hU_eq : U = Submodule.span ℂ (S_gen : Set (EuclideanSpace ℂ (IL × IL))) := by
      dsimp only [U, S_gen]; rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rw [hU_eq]
    refine (finrank_span_le_card _).trans ?_
    have htf : (S_gen : Set _).toFinset = S_gen := by ext v; simp
    rw [htf]
    exact Finset.card_image_le.trans (by rw [Finset.card_fin])
  -- Choose an orthonormal basis `{b_k}` of `U` (size `r = finrank U ≤ D.q`) and form `P = I - ∑ b_k b_kᴴ`.
  let b := stdOrthonormalBasis ℂ U
  let r := Module.finrank ℂ U
  let proj_k : Fin r → Matrix (IL × IL) (IL × IL) ℂ := fun k =>
    Matrix.of fun p q => (b k : EuclideanSpace ℂ (IL × IL)) p * star ((b k : EuclideanSpace ℂ (IL × IL)) q)
  let Q : Matrix (IL × IL) (IL × IL) ℂ := ∑ k : Fin r, proj_k k
  let P : Matrix (IL × IL) (IL × IL) ℂ := 1 - Q
  have hP_herm : P.IsHermitian := by
    ext p q
    simp only [P, Q, proj_k, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.sum_apply, Matrix.of_apply, star_sub, star_sum, StarMul.star_mul, star_star]
    refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun k _ => rfl)
    by_cases h : p = q <;> simp [h, eq_comm]
  have hP_sq : P * P = P := by
    have hQQ : Q * Q = Q := by
      ext p q
      simp only [Q, proj_k, Matrix.mul_apply, Matrix.sum_apply, Matrix.of_apply]
      calc ∑ t, (∑ k1 : Fin r, (b k1 : EuclideanSpace ℂ (IL × IL)) p * star ((b k1 : EuclideanSpace ℂ (IL × IL)) t)) *
                (∑ k2 : Fin r, (b k2 : EuclideanSpace ℂ (IL × IL)) t * star ((b k2 : EuclideanSpace ℂ (IL × IL)) q))
          = ∑ k1 : Fin r, ∑ k2 : Fin r,
              ((b k1 : EuclideanSpace ℂ (IL × IL)) p * star ((b k2 : EuclideanSpace ℂ (IL × IL)) q)) *
              (@inner ℂ _ _ (b k1 : EuclideanSpace ℂ (IL × IL)) (b k2 : EuclideanSpace ℂ (IL × IL))) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine (Finset.sum_congr rfl fun k1 _ => Finset.sum_comm).trans ?_
              refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
              simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              change (b k1 : EuclideanSpace ℂ (IL × IL)) p * star ((b k1 : EuclideanSpace ℂ (IL × IL)) t) *
                  ((b k2 : EuclideanSpace ℂ (IL × IL)) t * star ((b k2 : EuclideanSpace ℂ (IL × IL)) q)) =
                (b k1 : EuclideanSpace ℂ (IL × IL)) p * star ((b k2 : EuclideanSpace ℂ (IL × IL)) q) *
                  (star ((b k1 : EuclideanSpace ℂ (IL × IL)) t) * (b k2 : EuclideanSpace ℂ (IL × IL)) t)
              ring
        _ = ∑ k1 : Fin r, (b k1 : EuclideanSpace ℂ (IL × IL)) p * star ((b k1 : EuclideanSpace ℂ (IL × IL)) q) := by
              refine Finset.sum_congr rfl fun k1 _ => ?_
              rw [Finset.sum_eq_single k1]
              · have ho : @inner ℂ _ _ (b k1 : EuclideanSpace ℂ (IL × IL)) (b k1 : EuclideanSpace ℂ (IL × IL)) = 1 := by
                  have h1 : ‖(b k1 : EuclideanSpace ℂ (IL × IL))‖ = 1 := by
                    simpa only [Submodule.coe_norm] using b.orthonormal.1 k1
                  have hns : ‖(b k1 : EuclideanSpace ℂ (IL × IL))‖ ^ 2 = 1 := by rw [h1, one_pow]
                  apply Complex.ext
                  · rwa [euclidean_inner_self_re]
                  · exact (inner_self_im (𝕜 := ℂ) (b k1 : EuclideanSpace ℂ (IL × IL))).trans Complex.one_im.symm
                rw [ho, mul_one]
              · intro k2 _ hk2
                have ho : @inner ℂ _ _ (b k1 : EuclideanSpace ℂ (IL × IL)) (b k2 : EuclideanSpace ℂ (IL × IL)) = 0 :=
                  b.orthonormal.2 (Ne.symm hk2)
                rw [ho, mul_zero]
              · intro hc; exact absurd (Finset.mem_univ _) hc
    show (1 - Q) * (1 - Q) = 1 - Q
    rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, hQQ, sub_self, sub_zero]
  -- `P` kills every vector in `U`, hence kills `bipartiteRearrange approx`!
  have hP_kill_U : ∀ v ∈ U, P.mulVec (v : IL × IL → ℂ) = 0 := by
    intro v hv
    have hv_exp : v = ∑ k : Fin r, (@inner ℂ _ _ (b k : EuclideanSpace ℂ (IL × IL)) v) •
        (b k : EuclideanSpace ℂ (IL × IL)) := by
      have hrep := b.sum_repr ⟨v, hv⟩
      have hc : ∑ k : Fin r, (b.repr ⟨v, hv⟩ k) • (b k : EuclideanSpace ℂ (IL × IL)) = v :=
        (Submodule.coe_sum U _ _).symm.trans (congrArg Subtype.val hrep)
      have hc' : ∑ k : Fin r, (@inner ℂ _ _ (b k : EuclideanSpace ℂ (IL × IL)) v) •
          (b k : EuclideanSpace ℂ (IL × IL)) = v :=
        (Finset.sum_congr rfl fun k _ => by rw [b.repr_apply_apply ⟨v, hv⟩ k]; rfl).trans hc
      exact hc'.symm
    ext p
    rw [show P = 1 - Q from rfl, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply]
    have hQv : Q.mulVec (v : IL × IL → ℂ) p = v p := by
      simp only [Q, proj_k, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.of_apply]
      rw [Finset.sum_congr rfl (fun q (_ : q ∈ Finset.univ) => Finset.sum_mul Finset.univ _ (v q)),
        Finset.sum_comm]
      conv_rhs => rw [hv_exp]
      have hsum_eval : ∀ (s : Finset (Fin r)) (f : Fin r → EuclideanSpace ℂ (IL × IL)),
          (∑ k ∈ s, f k) p = ∑ k ∈ s, f k p := by
        intro s f; induction s using Finset.induction_on with
        | empty => rfl
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
      rw [hsum_eval]
      simp only [PiLp.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change _ = (∑ q, star ((b k : EuclideanSpace ℂ (IL × IL)) q) * v q) * (b k : EuclideanSpace ℂ (IL × IL)) p
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hQv, sub_self]
  have hP_approx : P * bipartiteRearrange approx = 0 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    have hcol_mem : (WithLp.equiv 2 (IL × IL → ℂ)).symm (fun s => bipartiteRearrange approx s q) ∈ U := by
      have hcol_eq : (WithLp.equiv 2 (IL × IL → ℂ)).symm (fun s => bipartiteRearrange approx s q) =
          ∑ u : Fin D.q, (D.B u q.1 q.2) •
            (WithLp.equiv 2 (IL × IL → ℂ)).symm (fun s => D.A u s.1 s.2) := by
        ext s; change approx (s.1, q.1) (s.2, q.2) = _
        conv_lhs => rw [D.eq_sum]
        have hsum_eval : ∀ (t : Finset (Fin D.q)) (f : Fin D.q → EuclideanSpace ℂ (IL × IL)),
            (∑ u ∈ t, f u) s = ∑ u ∈ t, f u s := by
          intro t f; induction t using Finset.induction_on with
          | empty => rfl
          | @insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
        rw [hsum_eval]
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply,
          WithLp.equiv_symm_pi_apply, PiLp.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun u _ => mul_comm _ _
      rw [hcol_eq]
      exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
    exact congrFun (hP_kill_U _ hcol_mem) p
  -- Hence `Tr(P * ρ_{L L̄}) = ‖P * C‖_2² / Z_β = ‖P * (C - C_approx)‖_2² / Z_β ≤ ‖A_β - approx‖_2² / Z_β`!
  have hP_op : opNorm P ≤ 1 := by
    refine opNorm_le_of_mulVec P zero_le_one fun x => ?_
    rw [one_mul]
    have hsq : ‖Matrix.toEuclideanLin P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      set y := Matrix.toEuclideanLin P x
      have hmul : Matrix.toEuclideanLin P y = y := by
        ext p; change (P.mulVec (P.mulVec x)) p = (P.mulVec x) p
        rw [Matrix.mulVec_mulVec, hP_sq]
      have horth : @inner ℂ _ _ y (x - y) = 0 := by
        have hyx : @inner ℂ _ _ y x = @inner ℂ _ _ y y := by
          calc @inner ℂ _ _ y x
              = @inner ℂ _ _ (Matrix.toEuclideanLin Pᴴ y) x := by rw [hP_herm.eq, hmul]
            _ = @inner ℂ _ _ y (Matrix.toEuclideanLin P x) := (euclidean_inner_mulVec P x y).symm
            _ = @inner ℂ _ _ y y := rfl
        rw [inner_sub_right, hyx, sub_self]
      have hpyth : ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖x - y‖ ^ 2 := by
        have hx_eq : x = y + (x - y) := (add_sub_cancel y x).symm
        conv_lhs => rw [hx_eq]
        rw [← euclidean_inner_self_re, ← euclidean_inner_self_re y, ← euclidean_inner_self_re (x - y),
          inner_add_left, inner_add_right, inner_add_right, horth,
          show @inner ℂ _ _ (x - y) y = 0 by rw [← inner_conj_symm, horth, map_zero]]
        simp [Complex.add_re]
      linarith [sq_nonneg ‖x - y‖]
    nlinarith [norm_nonneg (Matrix.toEuclideanLin P x), norm_nonneg x]
  have htr_le : (P * purifiedMarginalLL H β).trace.re ≤
      hsNorm (A_beta H β - approx) ^ 2 / Z_beta H β := by
    set C := bipartiteRearrange (A_beta H β)
    set Ca := bipartiteRearrange approx
    have hP_sub : P * C = P * (C - Ca) := by rw [Matrix.mul_sub, hP_approx, sub_zero]
    have htr_eq : (P * purifiedMarginalLL H β).trace.re = hsNorm (P * C) ^ 2 / Z_beta H β := by
      unfold purifiedMarginalLL
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hcast : ((Z_beta H β : ℂ)⁻¹) = (((Z_beta H β)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, div_eq_inv_mul]
      congr 1
      rw [hsNorm_sq_eq_trace_mul_conj_re, Matrix.conjTranspose_mul, hP_herm.eq]
      have hcyc := Matrix.trace_mul_comm (P * C) (Cᴴ * P)
      rw [hcyc]
      have : Cᴴ * P * (P * C) = Cᴴ * (P * C) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P P C, hP_sq]
      rw [this, Matrix.trace_mul_comm Cᴴ (P * C)]
      simp only [Matrix.mul_assoc]
    rw [htr_eq, hP_sub]
    refine div_le_div_of_nonneg_right ?_ (Z_beta_pos hH β).le
    have h1 := hsNorm_mul_le_opNorm_hsNorm P (C - Ca)
    have h2 : hsNorm (P * (C - Ca)) ≤ hsNorm (C - Ca) :=
      h1.trans (by nlinarith [hsNorm_nonneg (C - Ca)])
    have h3 : hsNorm (C - Ca) = hsNorm (A_beta H β - approx) := by
      have : C - Ca = bipartiteRearrange (A_beta H β - approx) := rfl
      rw [this, hsNorm_bipartiteRearrange]
    rw [h3] at h2
    nlinarith [hsNorm_nonneg (P * (C - Ca)), hsNorm_nonneg (A_beta H β - approx)]
  -- Expand `Tr(P * ρ_{L L̄}) = ∑_i w_i λ_i` with `0 ≤ w_i ≤ 1` and `∑_i (1 - w_i) = r ≤ D.q`.
  let w : IL × IL → ℝ := fun i =>
    (star (hρ.eigenvectorBasis i : IL × IL → ℂ) ⬝ᵥ P.mulVec (hρ.eigenvectorBasis i : IL × IL → ℂ)).re
  have htr_w : (P * purifiedMarginalLL H β).trace.re = ∑ i : IL × IL, w i * hρ.eigenvalues i := by
    have hspec := hermitian_spectral_eq hρ
    conv_lhs => arg 1; arg 1; arg 2; rw [hspec]
    have h1 := Matrix.trace_mul_comm (P * (hρ.eigenvectorUnitary : Matrix _ _ ℂ) *
      Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ))) (hρ.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ
    simp only [Matrix.mul_assoc] at h1 ⊢
    rw [h1, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have he : ∑ j, (hρ.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ i j *
        (∑ k, P j k * ((hρ.eigenvectorUnitary : Matrix _ _ ℂ) k i * (hρ.eigenvalues i : ℂ))) =
        (star (hρ.eigenvectorBasis i : IL × IL → ℂ) ⬝ᵥ P.mulVec (hρ.eigenvectorBasis i : IL × IL → ℂ)) *
        (hρ.eigenvalues i : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hcol : ∀ a, (hρ.eigenvectorUnitary : Matrix _ _ ℂ) a i = hρ.eigenvectorBasis i a := fun _ => rfl
      simp only [hcol]; ring
    rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hw_bounds : ∀ i : IL × IL, 0 ≤ w i ∧ w i ≤ 1 := fun i => by
    have hnorm : ‖hρ.eigenvectorBasis i‖ = 1 := hρ.eigenvectorBasis.orthonormal.1 i
    have hP_vec : w i = ‖Matrix.toEuclideanLin P (hρ.eigenvectorBasis i)‖ ^ 2 := by
      have hmul : Matrix.toEuclideanLin P (Matrix.toEuclideanLin P (hρ.eigenvectorBasis i)) =
          Matrix.toEuclideanLin P (hρ.eigenvectorBasis i) := by
        ext p; change (P.mulVec (P.mulVec _)) p = (P.mulVec _) p; rw [Matrix.mulVec_mulVec, hP_sq]
      symm
      calc ‖Matrix.toEuclideanLin P (hρ.eigenvectorBasis i)‖ ^ 2
          = (@inner ℂ _ _ (Matrix.toEuclideanLin P (hρ.eigenvectorBasis i))
              (Matrix.toEuclideanLin P (hρ.eigenvectorBasis i))).re :=
              (euclidean_inner_self_re _).symm
        _ = (@inner ℂ _ _ (Matrix.toEuclideanLin Pᴴ (hρ.eigenvectorBasis i))
              (Matrix.toEuclideanLin P (hρ.eigenvectorBasis i))).re := by rw [hP_herm.eq]
        _ = (@inner ℂ _ _ (hρ.eigenvectorBasis i)
              (Matrix.toEuclideanLin P (Matrix.toEuclideanLin P (hρ.eigenvectorBasis i)))).re := by
              rw [← euclidean_inner_mulVec]
        _ = w i := by
              rw [hmul, EuclideanSpace.inner_eq_star_dotProduct]
              simp only [w, dotProduct, Pi.star_apply, Matrix.toEuclideanLin_apply,
                WithLp.equiv_symm_pi_apply]
              rfl
    refine ⟨hP_vec ▸ sq_nonneg _, ?_⟩
    rw [hP_vec]
    have hm : ‖Matrix.toEuclideanLin P (hρ.eigenvectorBasis i)‖ ≤ 1 := by
      calc ‖Matrix.toEuclideanLin P (hρ.eigenvectorBasis i)‖
          ≤ opNorm P * ‖hρ.eigenvectorBasis i‖ := opNorm_mulVec_le P _
        _ = opNorm P := by rw [hnorm, mul_one]
        _ ≤ 1 := hP_op
    nlinarith [norm_nonneg (Matrix.toEuclideanLin P (hρ.eigenvectorBasis i))]
  have hsum_1_sub_w : ∑ i : IL × IL, (1 - w i) = (r : ℝ) := by
    have htrP : P.trace.re = (K : ℝ) - (r : ℝ) := by
      simp only [P, Q, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_sum, Complex.sub_re,
        Complex.natCast_re, Complex.re_sum]
      refine congrArg ((K : ℝ) - ·) ?_
      calc ∑ k : Fin r, (proj_k k).trace.re
          = ∑ k : Fin r, ‖(b k : EuclideanSpace ℂ (IL × IL))‖ ^ 2 := Finset.sum_congr rfl fun k _ => by
              rw [euclidean_norm_sq, Matrix.trace, Complex.re_sum]
              exact Finset.sum_congr rfl fun p _ => by
                simp only [Matrix.diag_apply, proj_k, Matrix.of_apply]
                exact complex_mul_star_self_re _
        _ = ∑ _k : Fin r, (1 : ℝ) := Finset.sum_congr rfl fun k _ => by
              have h1 : ‖(b k : EuclideanSpace ℂ (IL × IL))‖ = 1 := by
                simpa only [Submodule.coe_norm] using b.orthonormal.1 k
              rw [h1, one_pow]
        _ = (r : ℝ) := by simp [Finset.sum_const]
    have htrP_w : P.trace.re = ∑ i : IL × IL, w i := by
      have : P.trace = ((hρ.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ * P * (hρ.eigenvectorUnitary : Matrix _ _ ℂ)).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_mul_conjTranspose, Matrix.one_mul]
      rw [this, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
        Pi.star_apply, Matrix.mulVec]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        change star ((hρ.eigenvectorUnitary : Matrix _ _ ℂ) j i) * P j k * (hρ.eigenvectorUnitary : Matrix _ _ ℂ) k i =
          star (hρ.eigenvectorBasis i j) * (P j k * hρ.eigenvectorBasis i k)
        have hcol : ∀ a, (hρ.eigenvectorUnitary : Matrix _ _ ℂ) a i = hρ.eigenvectorBasis i a := fun _ => rfl
        simp only [hcol]; ring
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← htrP_w, htrP]
    ring
  -- Pick `S_top` of size `min D.q K` containing the largest eigenvalues of `hρ`.
  have hpick : ∀ m : ℕ, ∃ S : Finset (IL × IL), S.card = min m K ∧
      ∀ i ∈ S, ∀ j ∈ Sᶜ, hρ.eigenvalues j ≤ hρ.eigenvalues i := by
    intro m
    induction m with
    | zero => exact ⟨∅, by simp, fun i hi => by simp at hi⟩
    | succ m ih =>
      obtain ⟨S, hSc, hord⟩ := ih
      by_cases hfull : Sᶜ.Nonempty
      · obtain ⟨jmax, hjmax, hmax⟩ := Finset.exists_max_image Sᶜ hρ.eigenvalues hfull
        refine ⟨insert jmax S, ?_, ?_⟩
        · rw [Finset.card_insert_of_not_mem (Finset.mem_compl.mp hjmax), hSc]
          have hlt : S.card < K := by
            have hcc : Sᶜ.card = K - S.card := Finset.card_compl S
            have hpos : 0 < Sᶜ.card := hfull.card_pos
            omega
          rw [hSc] at hlt
          by_cases hm : m ≤ K
          · rw [min_eq_left hm] at hlt ⊢; rw [min_eq_left (by omega)]
          · rw [min_eq_right (le_of_not_ge hm)] at hlt; omega
        · intro i hi j hj
          have hjS : j ∈ Sᶜ := Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp hj) (Finset.mem_insert_of_mem hm)
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · exact hmax j hjS
          · exact hord i hiS j hjS
      · rw [Finset.not_nonempty_iff_eq_empty] at hfull
        have hSc_K : S.card = K := by
          have hcc : Sᶜ.card = K - S.card := Finset.card_compl S
          rw [hfull, Finset.card_empty] at hcc
          have hle : S.card ≤ K := Finset.card_le_univ S
          omega
        refine ⟨S, ?_, fun i _ j hj => by simp [hfull] at hj⟩
        rw [hSc_K]
        by_cases hm : m ≤ K
        · have : m = K := by rw [hSc, min_eq_left hm] at hSc_K; exact hSc_K
          rw [min_eq_right (by omega)]
        · rw [min_eq_right (by omega)]
  obtain ⟨S_top, hS_card, hS_ord⟩ := hpick D.q
  have hS_le : S_top.card ≤ D.q := by rw [hS_card]; exact min_le_left _ _
  refine ⟨S_top, hS_le, ?_⟩
  by_cases hc : S_topᶜ.Nonempty
  · obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image S_topᶜ hρ.eigenvalues hc
    set imin := hρ.eigenvalues j0
    have himin : ∀ i ∈ S_top, imin ≤ hρ.eigenvalues i := fun i hi => hS_ord i hi j0 hj0
    have hge_all : ∀ j ∈ S_topᶜ, hρ.eigenvalues j ≤ imin := hmax
    have hdiff_nn : 0 ≤ ∑ i : IL × IL, w i * hρ.eigenvalues i - ∑ i ∈ S_topᶜ, hρ.eigenvalues i := by
      have hr_le : (r : ℝ) ≤ (S_top.card : ℝ) := by
        by_cases hqK : D.q ≤ K
        · rw [hS_card, min_eq_left hqK]; exact_mod_cast hfin_U
        · have : r ≤ K := (Submodule.finrank_le U).trans_eq (by simp [K, finrank_euclideanSpace])
          rw [hS_card, min_eq_right (le_of_not_ge hqK)]; exact_mod_cast this
      have hrewrite : ∑ i : IL × IL, w i * hρ.eigenvalues i - ∑ i ∈ S_topᶜ, hρ.eigenvalues i =
          ∑ i ∈ S_top, w i * hρ.eigenvalues i - ∑ j ∈ S_topᶜ, (1 - w j) * hρ.eigenvalues j := by
        rw [← Finset.sum_add_sum_compl S_top (fun i => w i * hρ.eigenvalues i),
          add_sub_assoc, ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hrewrite]
      have h1 : imin * ∑ i ∈ S_top, w i ≤ ∑ i ∈ S_top, w i * hρ.eigenvalues i := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => by nlinarith [(hw_bounds i).1, himin i hi]
      have h2 : ∑ j ∈ S_topᶜ, (1 - w j) * hρ.eigenvalues j ≤ imin * ∑ j ∈ S_topᶜ, (1 - w j) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj => by nlinarith [(hw_bounds j).2, hge_all j hj]
      have hbal : ∑ j ∈ S_topᶜ, (1 - w j) ≤ ∑ i ∈ S_top, w i := by
        have htot := Finset.sum_add_sum_compl S_top (fun i => 1 - w i)
        rw [hsum_1_sub_w] at htot
        have hS1 : ∑ i ∈ S_top, (1 - w i) = (S_top.card : ℝ) - ∑ i ∈ S_top, w i := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        linarith
      have hmin_nn : 0 ≤ imin := purifiedMarginalLL_eigs_nonneg hH β j0
      nlinarith
    linarith [htr_w, htr_le]
  · rw [Finset.not_nonempty_iff_eq_empty] at hc
    rw [hc, Finset.sum_empty]
    exact div_nonneg (sq_nonneg _) (Z_beta_pos hH β).le


private lemma opNorm_sum_le {α ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (u : Finset α) (f : α → Matrix ι ι ℂ) :
    opNorm (∑ i ∈ u, f i) ≤ ∑ i ∈ u, opNorm (f i) := by
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine opNorm_le_of_mulVec (0 : Matrix ι ι ℂ) le_rfl fun x => ?_
    have h0 : ‖Matrix.toEuclideanLin (0 : Matrix ι ι ℂ) x‖ = 0 := by
      have hsq : ‖Matrix.toEuclideanLin (0 : Matrix ι ι ℂ) x‖ ^ 2 = 0 := by
        rw [euclidean_norm_sq]; simp [Matrix.toEuclideanLin_apply]
      nlinarith [norm_nonneg (Matrix.toEuclideanLin (0 : Matrix ι ι ℂ) x)]
    simp [h0]
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (opNorm_add_le _ _).trans (add_le_add_left ih _)

set_option maxHeartbeats 800000 in
private lemma bigradedC_tot_eq_cauchy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H_op H0 V : Matrix ι ι ℂ) (hdecomp : H0 + V = H_op) (M : ℕ) :
    ∑ q ∈ Finset.range (M + 1),
      bigradedC (fun r => ((r.factorial : ℂ)⁻¹) • nestedAd H0 r V) M q =
    ∑ a ∈ Finset.range (M + 1),
      ((-1 : ℂ) ^ a * ((a.factorial : ℂ)⁻¹ * ((M - a).factorial : ℂ)⁻¹)) •
        (H_op ^ a * H0 ^ (M - a)) := by
  let W : ℕ → Matrix ι ι ℂ := fun r => ((r.factorial : ℂ)⁻¹) • nestedAd H0 r V
  let C_tot : ℕ → Matrix ι ι ℂ := fun M => ∑ q ∈ Finset.range (M + 1), bigradedC W M q
  have hC_rec : ∀ M : ℕ, ((M + 1 : ℕ) : ℂ) • C_tot (M + 1) =
      -∑ r : Fin (M + 1), ((-1 : ℂ) ^ r.1) • (C_tot (M - r.1) * W r.1) := by
    intro M
    simp only [C_tot]
    rw [Finset.sum_range_succ' (n := M + 1)]
    have hz : bigradedC W (M + 1) 0 = 0 := rfl
    rw [hz, add_zero, Finset.smul_sum]
    have hterm : ∀ q ∈ Finset.range (M + 1),
        ((M + 1 : ℕ) : ℂ) • bigradedC W (M + 1) (q + 1) =
        -∑ r : Fin (M + 1), ((-1 : ℂ) ^ r.1) • (bigradedC W (M - r.1) q * W r.1) := fun q _ => by
      simp only [bigradedC, smul_neg, smul_smul, mul_neg]
      rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)), neg_one_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, neg_inj, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.smul_sum, ← Finset.sum_mul]
    congr 1; congr 1
    refine (Finset.sum_subset (Finset.range_mono (by omega : M - r.1 + 1 ≤ M + 1)) fun q _hq hnr => ?_).symm
    have hlt : M - r.1 < q := by
      by_contra hle; exact hnr (Finset.mem_range.mpr (by omega))
    exact bigradedC_eq_zero_of_lt W hlt
  let D_coeff : ℕ → Matrix ι ι ℂ := fun M =>
    ∑ a ∈ Finset.range (M + 1),
      ((-1 : ℂ) ^ a * ((a.factorial : ℂ)⁻¹ * ((M - a).factorial : ℂ)⁻¹)) •
        (H_op ^ a * H0 ^ (M - a))
  have hW_binom : ∀ r : ℕ, ((-1 : ℂ) ^ r) • W r =
      ∑ j ∈ Finset.range (r + 1),
        ((-1 : ℂ) ^ j * ((j.factorial : ℂ)⁻¹ * ((r - j).factorial : ℂ)⁻¹)) •
          (H0 ^ j * V * H0 ^ (r - j)) := by
    intro r; induction r with
    | zero => simp [W, nestedAd]
    | succ r ih =>
      have hstep : ((-1 : ℂ) ^ (r + 1)) • W (r + 1) =
          (((r + 1 : ℕ) : ℂ)⁻¹) • ((((-1 : ℂ) ^ r) • W r) * H0 - H0 * (((-1 : ℂ) ^ r) • W r)) := by
        have hfac : ((r + 1).factorial : ℂ) = ((r + 1 : ℕ) : ℂ) * (r.factorial : ℂ) := by
          rw [Nat.factorial_succ]; push_cast; rfl
        rw [pow_succ, mul_neg_one, neg_smul]
        simp only [W, nestedAd, adOp, hfac, _root_.mul_inv_rev, Matrix.smul_mul, Matrix.mul_smul,
          smul_sub, neg_sub, smul_smul]
        refine congrArg₂ (· - ·) (congrArg₂ (· • ·) (by ring) rfl) (congrArg₂ (· • ·) (by ring) rfl)
      rw [hstep, ih, Finset.sum_mul, Finset.mul_sum]
      have hmulR : (∑ j ∈ Finset.range (r + 1),
            ((-1 : ℂ) ^ j * ((j.factorial : ℂ)⁻¹ * ((r - j).factorial : ℂ)⁻¹)) • (H0 ^ j * V * H0 ^ (r - j)) * H0) =
          ∑ j ∈ Finset.range (r + 1),
            ((-1 : ℂ) ^ j * ((j.factorial : ℂ)⁻¹ * ((r - j).factorial : ℂ)⁻¹)) • (H0 ^ j * V * H0 ^ (r + 1 - j)) :=
        Finset.sum_congr rfl fun j hj => by
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Matrix.smul_mul, Matrix.mul_assoc, ← pow_succ, show r - j + 1 = r + 1 - j by omega]
      have hmulL : -(∑ j ∈ Finset.range (r + 1),
            H0 * (((-1 : ℂ) ^ j * ((j.factorial : ℂ)⁻¹ * ((r - j).factorial : ℂ)⁻¹)) • (H0 ^ j * V * H0 ^ (r - j)))) =
          ∑ j ∈ Finset.range (r + 1),
            ((-1 : ℂ) ^ (j + 1) * ((j.factorial : ℂ)⁻¹ * ((r - j).factorial : ℂ)⁻¹)) • (H0 ^ (j + 1) * V * H0 ^ (r - j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_succ',
          ← neg_smul, pow_succ]; congr 1; ring
      rw [sub_eq_add_neg, hmulR, hmulL]
      have hr_ne : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      let termF : ℕ → Matrix ι ι ℂ := fun j => H0 ^ j * V * H0 ^ (r + 1 - j)
      have hA1 : ∑ j ∈ Finset.range (r + 1),
            ((-1 : ℂ) ^ j * ((j.factorial : ℂ)⁻¹ * ((r - j).factorial : ℂ)⁻¹)) • termF j =
          ∑ j ∈ Finset.range (r + 2),
            (if j ≤ r then (-1 : ℂ) ^ j * ((j.factorial : ℂ)⁻¹ * ((r - j).factorial : ℂ)⁻¹) else 0) • termF j := by
        rw [Finset.sum_range_succ (n := r + 1)]
        simp only [show ¬(r + 1 ≤ r) by omega, ↓reduceIte, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun j hj => by
          rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      have hA2 : ∑ j ∈ Finset.range (r + 1),
            ((-1 : ℂ) ^ (j + 1) * ((j.factorial : ℂ)⁻¹ * ((r - j).factorial : ℂ)⁻¹)) • (H0 ^ (j + 1) * V * H0 ^ (r - j)) =
          ∑ j ∈ Finset.range (r + 2),
            (if 1 ≤ j then (-1 : ℂ) ^ j * (((j - 1).factorial : ℂ)⁻¹ * ((r + 1 - j).factorial : ℂ)⁻¹) else 0) • termF j := by
        rw [Finset.sum_range_succ' (n := r + 1)]; simp only [Nat.lt_irrefl, not_le_of_gt Nat.zero_lt_one,
          ↓reduceIte, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Nat.succ_eq_add_one, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, termF,
          show r + 1 - (j + 1) = r - j by omega]
      change (((r + 1 : ℕ) : ℂ)⁻¹) • ((∑ j ∈ Finset.range (r + 1),
            ((-1 : ℂ) ^ j * ((j.factorial : ℂ)⁻¹ * ((r - j).factorial : ℂ)⁻¹)) • termF j) +
          ∑ j ∈ Finset.range (r + 1),
            ((-1 : ℂ) ^ (j + 1) * ((j.factorial : ℂ)⁻¹ * ((r - j).factorial : ℂ)⁻¹)) • (H0 ^ (j + 1) * V * H0 ^ (r - j))) =
          ∑ j ∈ Finset.range (r + 2),
            ((-1 : ℂ) ^ j * ((j.factorial : ℂ)⁻¹ * ((r + 1 - j).factorial : ℂ)⁻¹)) • termF j
      rw [hA1, hA2, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← add_smul, smul_smul]; congr 1
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.zero_le, ↓reduceIte, show ¬(1 ≤ 0) by omega, add_zero, Nat.sub_zero,
          Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero]
        rw [Nat.factorial_succ]; push_cast; field_simp [hr_ne]
      · by_cases hjr : j = r + 1
        · subst hjr
          simp only [show ¬(r + 1 ≤ r) by omega, ↓reduceIte, show 1 ≤ r + 1 by omega, zero_add,
            Nat.add_sub_cancel, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one]
          rw [Nat.factorial_succ]; push_cast; field_simp [hr_ne]
        · have hj1 : 1 ≤ j := by omega
          have hjr' : j ≤ r := by omega
          simp only [hjr', hj1, ↓reduceIte]
          have hf1 : (j.factorial : ℂ) = (j : ℂ) * ((j - 1).factorial : ℂ) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, Nat.factorial_succ]
            push_cast; rw [Nat.cast_sub hj1, Nat.cast_one]; ring
          have hf2 : ((r + 1 - j).factorial : ℂ) = ((r + 1 - j : ℕ) : ℂ) * ((r - j).factorial : ℂ) := by
            conv_lhs => rw [show r + 1 - j = (r - j) + 1 by omega, Nat.factorial_succ]
            have hsub1 : (r - j : ℕ) + 1 = r + 1 - j := by omega
            rw [Nat.cast_mul]; congr 1; exact_mod_cast hsub1
          have hn1 : ((j - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hn2 : ((r - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hjne : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
          have hrjne : ((r + 1 - j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [hf1, hf2]; rw [Nat.cast_sub hjle] at hrjne ⊢
          simp only [inv_eq_one_div]
          push_cast at hr_ne hrjne ⊢
          field_simp [hr_ne, hn1, hn2, hjne, hrjne]; ring
  have hD_rec : ∀ M : ℕ, ((M + 1 : ℕ) : ℂ) • D_coeff (M + 1) =
      -∑ r : Fin (M + 1), ((-1 : ℂ) ^ r.1) • (D_coeff (M - r.1) * W r.1) := by
    intro M
    have hcollapse : ∑ r : Fin (M + 1), ((-1 : ℂ) ^ r.1) • (D_coeff (M - r.1) * W r.1) =
        ∑ a ∈ Finset.range (M + 1),
          ((-1 : ℂ) ^ a * ((a.factorial : ℂ)⁻¹ * ((M - a).factorial : ℂ)⁻¹)) •
            (H_op ^ a * V * H0 ^ (M - a)) := by
      have hL1 : ∑ r : Fin (M + 1), ((-1 : ℂ) ^ r.1) • (D_coeff (M - r.1) * W r.1) =
          ∑ r ∈ Finset.range (M + 1), ∑ a ∈ Finset.range (M - r + 1), ∑ j ∈ Finset.range (r + 1),
            ((-1 : ℂ) ^ (a + j) * ((a.factorial : ℂ)⁻¹ * ((M - r - a).factorial : ℂ)⁻¹ *
              ((j.factorial : ℂ)⁻¹ * ((r - j).factorial : ℂ)⁻¹))) •
              (H_op ^ a * H0 ^ (M - r - a + j) * V * H0 ^ (r - j)) := by
        rw [Fin.sum_univ_eq_sum_range (fun r => ((-1 : ℂ) ^ r) • (D_coeff (M - r) * W r))]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Matrix.mul_smul, hW_binom r]; simp only [D_coeff, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1
        · rw [pow_add]; ring
        · rw [pow_add]; simp only [Matrix.mul_assoc]
      let S1 := (Finset.range (M + 1)).sigma fun r =>
        (Finset.range (M - r + 1)).sigma fun _ => Finset.range (r + 1)
      let S2 := (Finset.range (M + 1)).sigma fun a =>
        (Finset.range (M - a + 1)).sigma fun s => Finset.range (s + 1)
      have hS1_eq : (∑ x ∈ S1,
            ((-1 : ℂ) ^ (x.2.1 + x.2.2) * ((x.2.1.factorial : ℂ)⁻¹ * ((M - x.1 - x.2.1).factorial : ℂ)⁻¹ *
              ((x.2.2.factorial : ℂ)⁻¹ * ((x.1 - x.2.2).factorial : ℂ)⁻¹))) •
              (H_op ^ x.2.1 * H0 ^ (M - x.1 - x.2.1 + x.2.2) * V * H0 ^ (x.1 - x.2.2))) =
          ∑ r ∈ Finset.range (M + 1), ∑ a ∈ Finset.range (M - r + 1), ∑ j ∈ Finset.range (r + 1),
            ((-1 : ℂ) ^ (a + j) * ((a.factorial : ℂ)⁻¹ * ((M - r - a).factorial : ℂ)⁻¹ *
              ((j.factorial : ℂ)⁻¹ * ((r - j).factorial : ℂ)⁻¹))) •
              (H_op ^ a * H0 ^ (M - r - a + j) * V * H0 ^ (r - j)) := by
        simp only [S1, Finset.sum_sigma']
      rw [hL1, ← hS1_eq]
      have hbij : ∑ x ∈ S1,
            ((-1 : ℂ) ^ (x.2.1 + x.2.2) * ((x.2.1.factorial : ℂ)⁻¹ * ((M - x.1 - x.2.1).factorial : ℂ)⁻¹ *
              ((x.2.2.factorial : ℂ)⁻¹ * ((x.1 - x.2.2).factorial : ℂ)⁻¹))) •
              (H_op ^ x.2.1 * H0 ^ (M - x.1 - x.2.1 + x.2.2) * V * H0 ^ (x.1 - x.2.2)) =
          ∑ y ∈ S2,
            ((-1 : ℂ) ^ (y.1 + y.2.2) * ((y.1.factorial : ℂ)⁻¹ * ((y.2.1 - y.2.2).factorial : ℂ)⁻¹ *
              ((y.2.2.factorial : ℂ)⁻¹ * ((M - y.1 - y.2.1).factorial : ℂ)⁻¹))) •
              (H_op ^ y.1 * H0 ^ y.2.1 * V * H0 ^ (M - y.1 - y.2.1)) := by
        refine Finset.sum_bij (fun x _ => ⟨x.2.1, ⟨M - x.1 - x.2.1 + x.2.2, x.2.2⟩⟩)
          (fun x hx => ?_) (fun x1 hx1 x2 hx2 he => ?_) (fun y hy => ?_) (fun x hx => ?_)
        · simp only [S1, S2, Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
        · simp only [S1, Finset.mem_sigma, Finset.mem_range] at hx1 hx2
          dsimp only at he
          cases x1 with | mk r1 p1 => cases p1 with | mk a1 j1 =>
          cases x2 with | mk r2 p2 => cases p2 with | mk a2 j2 =>
          dsimp only at hx1 hx2
          have h1 : a1 = a2 := congrArg Sigma.fst he
          subst h1
          have h23 : (⟨M - r1 - a1 + j1, j1⟩ : (s : ℕ) × ℕ) = ⟨M - r2 - a1 + j2, j2⟩ :=
            eq_of_heq (Sigma.mk.inj_iff.mp he).2
          have h2 : M - r1 - a1 + j1 = M - r2 - a1 + j2 := congrArg Sigma.fst h23
          have h3 : j1 = j2 := eq_of_heq (Sigma.mk.inj_iff.mp h23).2
          subst h3
          have h0 : r1 = r2 := by omega
          subst h0; rfl
        · cases y with | mk a p => cases p with | mk s j =>
          simp only [S1, S2, Finset.mem_sigma, Finset.mem_range] at hy ⊢
          refine ⟨⟨M - a - s + j, ⟨a, j⟩⟩, by dsimp only; omega, ?_⟩
          dsimp only
          have hs_eq : M - (M - a - s + j) - a + j = s := by omega
          rw [hs_eq]
        · cases x with | mk r p => cases p with | mk a j =>
          simp only [S1, Finset.mem_sigma, Finset.mem_range] at hx
          dsimp only at hx ⊢
          have h1 : M - r - a + j - j = M - r - a := by omega
          have h2 : M - a - (M - r - a + j) = r - j := by omega
          rw [h1, h2]
      have hS2_eq : (∑ y ∈ S2,
            ((-1 : ℂ) ^ (y.1 + y.2.2) * ((y.1.factorial : ℂ)⁻¹ * ((y.2.1 - y.2.2).factorial : ℂ)⁻¹ *
              ((y.2.2.factorial : ℂ)⁻¹ * ((M - y.1 - y.2.1).factorial : ℂ)⁻¹))) •
              (H_op ^ y.1 * H0 ^ y.2.1 * V * H0 ^ (M - y.1 - y.2.1))) =
          ∑ a ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M - a + 1), ∑ j ∈ Finset.range (s + 1),
            ((-1 : ℂ) ^ (a + j) * ((a.factorial : ℂ)⁻¹ * ((s - j).factorial : ℂ)⁻¹ *
              ((j.factorial : ℂ)⁻¹ * ((M - a - s).factorial : ℂ)⁻¹))) •
              (H_op ^ a * H0 ^ s * V * H0 ^ (M - a - s)) := by
        simp only [S2, Finset.sum_sigma']
      rw [hbij, hS2_eq]
      refine Finset.sum_congr rfl fun a _ha => ?_
      rw [Finset.sum_eq_single 0]
      · simp [pow_zero]
      · intro s _hs hs0
        rw [← Finset.sum_smul]
        have hzero : ∑ j ∈ Finset.range (s + 1),
            ((-1 : ℂ) ^ (a + j) * ((a.factorial : ℂ)⁻¹ * ((s - j).factorial : ℂ)⁻¹ *
              ((j.factorial : ℂ)⁻¹ * ((M - a - s).factorial : ℂ)⁻¹))) = 0 := by
          have hfact : ∑ j ∈ Finset.range (s + 1),
              ((-1 : ℂ) ^ (a + j) * ((a.factorial : ℂ)⁻¹ * ((s - j).factorial : ℂ)⁻¹ *
                ((j.factorial : ℂ)⁻¹ * ((M - a - s).factorial : ℂ)⁻¹))) =
              ((-1 : ℂ) ^ a * (a.factorial : ℂ)⁻¹ * ((M - a - s).factorial : ℂ)⁻¹ * (s.factorial : ℂ)⁻¹) *
              ∑ j ∈ Finset.range (s + 1), (-1 : ℂ) ^ j * (1 : ℂ) ^ (s - j) * (Nat.choose s j : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hch : (Nat.choose s j : ℂ) * (j.factorial : ℂ) * ((s - j).factorial : ℂ) = (s.factorial : ℂ) := by
              exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjs
            have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hsf : ((s - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hst : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            rw [pow_add, one_pow, mul_one]; field_simp [hjf, hsf, hst]; rw [← hch]; ring
          rw [hfact, ← add_pow (-1 : ℂ) 1 s, neg_add_cancel, zero_pow hs0, mul_zero]
        rw [hzero, zero_smul]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos (M - a))) h
    rw [hcollapse]
    have hV_eq : V = H_op - H0 := eq_sub_of_add_eq' hdecomp
    have hexp : -(∑ a ∈ Finset.range (M + 1),
          ((-1 : ℂ) ^ a * ((a.factorial : ℂ)⁻¹ * ((M - a).factorial : ℂ)⁻¹)) •
            (H_op ^ a * V * H0 ^ (M - a))) =
        (∑ a ∈ Finset.range (M + 1),
          ((-1 : ℂ) ^ a * ((a.factorial : ℂ)⁻¹ * ((M - a).factorial : ℂ)⁻¹)) •
            (H_op ^ a * H0 ^ (M + 1 - a))) +
        (∑ a ∈ Finset.range (M + 1),
          ((-1 : ℂ) ^ (a + 1) * ((a.factorial : ℂ)⁻¹ * ((M - a).factorial : ℂ)⁻¹)) •
            (H_op ^ (a + 1) * H0 ^ (M - a))) := by
      rw [hV_eq, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have haM : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub, neg_sub, sub_eq_add_neg,
        Matrix.mul_assoc, ← pow_succ', show M - a + 1 = M + 1 - a by omega,
        Matrix.mul_assoc, ← Matrix.mul_assoc _ H_op, ← pow_succ,
        ← neg_smul, pow_succ]
      congr 1; ring
    rw [hexp]
    let termD : ℕ → Matrix ι ι ℂ := fun a => H_op ^ a * H0 ^ (M + 1 - a)
    have hD1 : ∑ a ∈ Finset.range (M + 1),
          ((-1 : ℂ) ^ a * ((a.factorial : ℂ)⁻¹ * ((M - a).factorial : ℂ)⁻¹)) • termD a =
        ∑ a ∈ Finset.range (M + 2),
          (if a ≤ M then (-1 : ℂ) ^ a * ((a.factorial : ℂ)⁻¹ * ((M - a).factorial : ℂ)⁻¹) else 0) • termD a := by
      rw [Finset.sum_range_succ (n := M + 1)]
      simp only [show ¬(M + 1 ≤ M) by omega, ↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun a ha => by
        rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
    have hD2 : ∑ a ∈ Finset.range (M + 1),
          ((-1 : ℂ) ^ (a + 1) * ((a.factorial : ℂ)⁻¹ * ((M - a).factorial : ℂ)⁻¹)) •
            (H_op ^ (a + 1) * H0 ^ (M - a)) =
        ∑ a ∈ Finset.range (M + 2),
          (if 1 ≤ a then (-1 : ℂ) ^ a * (((a - 1).factorial : ℂ)⁻¹ * ((M + 1 - a).factorial : ℂ)⁻¹) else 0) • termD a := by
      rw [Finset.sum_range_succ' (n := M + 1)]; simp only [not_le_of_gt Nat.zero_lt_one, ↓reduceIte,
        zero_smul, add_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Nat.succ_eq_add_one, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, termD,
        show M + 1 - (a + 1) = M - a by omega]
    change ((M + 1 : ℕ) : ℂ) • ∑ a ∈ Finset.range (M + 2),
          ((-1 : ℂ) ^ a * ((a.factorial : ℂ)⁻¹ * ((M + 1 - a).factorial : ℂ)⁻¹)) • termD a =
        (∑ a ∈ Finset.range (M + 1),
          ((-1 : ℂ) ^ a * ((a.factorial : ℂ)⁻¹ * ((M - a).factorial : ℂ)⁻¹)) • termD a) +
        (∑ a ∈ Finset.range (M + 1),
          ((-1 : ℂ) ^ (a + 1) * ((a.factorial : ℂ)⁻¹ * ((M - a).factorial : ℂ)⁻¹)) •
            (H_op ^ (a + 1) * H0 ^ (M - a)))
    rw [hD1, hD2, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haM1 : a ≤ M + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [← add_smul, smul_smul]; congr 1
    by_cases ha0 : a = 0
    · subst ha0
      simp only [Nat.zero_le, ↓reduceIte, show ¬(1 ≤ 0) by omega, add_zero, Nat.sub_zero,
        Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero]
      rw [Nat.factorial_succ]; push_cast
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)]
    · by_cases haM : a = M + 1
      · subst haM
        simp only [show ¬(M + 1 ≤ M) by omega, ↓reduceIte, show 1 ≤ M + 1 by omega, zero_add,
          Nat.add_sub_cancel, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one]
        rw [Nat.factorial_succ]; push_cast
        field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)]; ring
      · have ha1 : 1 ≤ a := by omega
        have haM' : a ≤ M := by omega
        simp only [haM', ha1, ↓reduceIte]
        have hf1 : (a.factorial : ℂ) = (a : ℂ) * ((a - 1).factorial : ℂ) := by
          conv_lhs => rw [show a = (a - 1) + 1 by omega, Nat.factorial_succ]
          push_cast; rw [Nat.cast_sub ha1, Nat.cast_one]; ring
        have hf2 : ((M + 1 - a).factorial : ℂ) = ((M + 1 - a : ℕ) : ℂ) * ((M - a).factorial : ℂ) := by
          conv_lhs => rw [show M + 1 - a = (M - a) + 1 by omega, Nat.factorial_succ]
          have hsub1 : (M - a : ℕ) + 1 = M + 1 - a := by omega
          rw [Nat.cast_mul]; congr 1; exact_mod_cast hsub1
        have hn1 : ((a - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hn2 : ((M - a).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hane : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha0
        have hMane : ((M + 1 - a : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hM1ne : ((M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
        rw [hf1, hf2]; rw [Nat.cast_sub haM1] at hMane ⊢
        simp only [inv_eq_one_div]
        push_cast at hM1ne hMane ⊢
        field_simp [hM1ne, hn1, hn2, hane, hMane]; ring
  induction M using Nat.strong_induction_on with
  | h M ih =>
    cases M with
    | zero => simp [C_tot, D_coeff, bigradedC]
    | succ M =>
      have h1 := hC_rec M
      have h2 := hD_rec M
      have heq_rhs : (∑ r : Fin (M + 1), ((-1 : ℂ) ^ r.1) • (C_tot (M - r.1) * W r.1)) =
          (∑ r : Fin (M + 1), ((-1 : ℂ) ^ r.1) • (D_coeff (M - r.1) * W r.1)) :=
        Finset.sum_congr rfl fun r _ => by
          have hsub : C_tot (M - r.1) = D_coeff (M - r.1) := ih (M - r.1) (by omega)
          rw [hsub]
      rw [heq_rhs, ← h2] at h1
      have hne : ((M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
      have hmul := congrArg (fun X => (((M + 1 : ℕ) : ℂ)⁻¹) • X) h1
      simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at hmul
      exact hmul

private lemma boltzmann_series_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (s : ℝ) :
    Tendsto (fun K => opNorm (boltzmannOp A s -
      ∑ a ∈ Finset.range (K + 1), ((a.factorial : ℂ)⁻¹) • (((-s : ℝ) : ℂ) • A) ^ a))
      atTop (nhds 0) := by
  have hpow : ∀ a : ℕ, (((-s : ℝ) : ℂ) • A) ^ a =
      (hA.eigenvectorUnitary : Matrix _ _ ℂ) *
        Matrix.diagonal (fun i => (((-s * hA.eigenvalues i) ^ a : ℝ) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := fun a => by
    induction a with
    | zero =>
      simp only [pow_zero, Complex.ofReal_one]
      have hd1 : Matrix.diagonal (fun _ : ι => (1 : ℂ)) = 1 := Matrix.diagonal_one
      rw [hd1, Matrix.mul_one, unitary_mul_conjTranspose]
    | succ a ih =>
      rw [pow_succ, ih]
      conv_lhs => arg 2; arg 2; rw [hermitian_spectral_eq hA]
      rw [Matrix.mul_smul]
      have hcancelU : ((hA.eigenvectorUnitary : Matrix _ _ ℂ) *
          Matrix.diagonal (fun i => (((-s * hA.eigenvalues i) ^ a : ℝ) : ℂ)) *
          (hA.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ) *
          ((hA.eigenvectorUnitary : Matrix _ _ ℂ) *
          Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
          (hA.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ) =
          (hA.eigenvectorUnitary : Matrix _ _ ℂ) *
          (Matrix.diagonal (fun i => (((-s * hA.eigenvalues i) ^ a : ℝ) : ℂ)) *
           Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) *
          (hA.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.one_mul]
      rw [hcancelU, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]; push_cast; rw [pow_succ]; ring
      · simp [Matrix.diagonal_apply_ne _ hij]
  have hbd : ∀ K : ℕ, opNorm (boltzmannOp A s -
        ∑ a ∈ Finset.range (K + 1), ((a.factorial : ℂ)⁻¹) • (((-s : ℝ) : ℂ) • A) ^ a) ≤
      ∑ i, |Real.exp (-s * hA.eigenvalues i) -
        ∑ a ∈ Finset.range (K + 1), (-s * hA.eigenvalues i) ^ a / (a.factorial : ℝ)| := fun K => by
    have hdiff : boltzmannOp A s -
        ∑ a ∈ Finset.range (K + 1), ((a.factorial : ℂ)⁻¹) • (((-s : ℝ) : ℂ) • A) ^ a =
        (hA.eigenvectorUnitary : Matrix _ _ ℂ) *
          Matrix.diagonal (fun i => ((Real.exp (-s * hA.eigenvalues i) -
            ∑ a ∈ Finset.range (K + 1), (-s * hA.eigenvalues i) ^ a / (a.factorial : ℝ) : ℝ) : ℂ)) *
          (hA.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
      rw [boltzmannOp_eq_hermFunc hA, hermFunc]
      have hsum_eq : ∑ a ∈ Finset.range (K + 1), ((a.factorial : ℂ)⁻¹) • (((-s : ℝ) : ℂ) • A) ^ a =
          (hA.eigenvectorUnitary : Matrix _ _ ℂ) *
            Matrix.diagonal (fun i => ((∑ a ∈ Finset.range (K + 1),
              (-s * hA.eigenvalues i) ^ a / (a.factorial : ℝ) : ℝ) : ℂ)) *
            (hA.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
        have hterm_eq : ∀ a : ℕ, ((a.factorial : ℂ)⁻¹) • (((-s : ℝ) : ℂ) • A) ^ a =
            (hA.eigenvectorUnitary : Matrix _ _ ℂ) *
              (((a.factorial : ℂ)⁻¹) • Matrix.diagonal (fun i => (((-s * hA.eigenvalues i) ^ a : ℝ) : ℂ))) *
              (hA.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := fun a => by
          rw [hpow a, ← Matrix.smul_mul, ← Matrix.mul_smul]
        simp_rw [hterm_eq]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        congr 2; ext i j
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq]; push_cast
          exact Finset.sum_congr rfl fun a _ => by ring
        · simp [Matrix.diagonal_apply_ne _ hij]
      rw [hsum_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal_apply_eq]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hdiff, opNorm_unitary_right _ ⟨_, unitary_conjTranspose_mem _⟩, opNorm_unitary_left]
    refine opNorm_diagonal_le _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Finset.single_le_sum
      (f := fun j => |Real.exp (-s * hA.eigenvalues j) -
        ∑ a ∈ Finset.range (K + 1), (-s * hA.eigenvalues j) ^ a / (a.factorial : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun K => opNorm_nonneg _) (Filter.Eventually.of_forall hbd)
  have hzero : (0 : ℝ) = ∑ _i : ι, (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_finset_sum _ fun i _ => ?_
  have htsum : HasSum (fun a : ℕ => (-s * hA.eigenvalues i) ^ a / (a.factorial : ℝ))
      (Real.exp (-s * hA.eigenvalues i)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ (-s * hA.eigenvalues i)
  have ht := htsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have habs := ((tendsto_const_nhds (x := Real.exp (-s * hA.eigenvalues i))).sub ht).abs
  simpa [Function.comp_def, sub_self, abs_zero] using habs

private lemma cauchy_prod_tail_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (uTerm vTerm : ℕ → Matrix ι ι ℂ) (c_u c_v : ℝ) (hcu : 0 ≤ c_u) (hcv : 0 ≤ c_v)
    (hu_bd : ∀ a : ℕ, opNorm (uTerm a) ≤ c_u ^ a / (a.factorial : ℝ))
    (hv_bd : ∀ b : ℕ, opNorm (vTerm b) ≤ c_v ^ b / (b.factorial : ℝ)) (K : ℕ) :
    opNorm ((∑ a ∈ Finset.range (K + 1), uTerm a) * (∑ b ∈ Finset.range (K + 1), vTerm b) -
      ∑ M ∈ Finset.range (2 * K + 1), ∑ a ∈ Finset.range (M + 1), uTerm a * vTerm (M - a)) ≤
    ((∑ a ∈ Finset.range (2 * K + 1), c_u ^ a / (a.factorial : ℝ)) -
     (∑ a ∈ Finset.range (K + 1), c_u ^ a / (a.factorial : ℝ))) * Real.exp c_v +
    Real.exp c_u *
    ((∑ b ∈ Finset.range (2 * K + 1), c_v ^ b / (b.factorial : ℝ)) -
     (∑ b ∈ Finset.range (K + 1), c_v ^ b / (b.factorial : ℝ))) := by
  let f : ℕ × ℕ → Matrix ι ι ℂ := fun p => uTerm p.1 * vTerm p.2
  let g : ℕ × ℕ → ℝ := fun p => (c_u ^ p.1 / (p.1.factorial : ℝ)) * (c_v ^ p.2 / (p.2.factorial : ℝ))
  have huF_nn : ∀ a : ℕ, 0 ≤ c_u ^ a / (a.factorial : ℝ) :=
    fun a => div_nonneg (pow_nonneg hcu a) (Nat.cast_nonneg _)
  have hvF_nn : ∀ b : ℕ, 0 ≤ c_v ^ b / (b.factorial : ℝ) :=
    fun b => div_nonneg (pow_nonneg hcv b) (Nat.cast_nonneg _)
  have hg_nn : ∀ p : ℕ × ℕ, 0 ≤ g p := fun p => mul_nonneg (huF_nn p.1) (hvF_nn p.2)
  let A : Finset (ℕ × ℕ) := Finset.range (K + 1) ×ˢ Finset.range (K + 1)
  let B_set : Finset (ℕ × ℕ) :=
    (Finset.range (2 * K + 1) ×ˢ Finset.range (2 * K + 1)).filter (fun p => p.1 + p.2 ≤ 2 * K)
  have hAB : A ⊆ B_set := fun p hp => by
    simp only [A, B_set, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hp ⊢; omega
  have hSuv : (∑ a ∈ Finset.range (K + 1), uTerm a) * (∑ b ∈ Finset.range (K + 1), vTerm b) =
      ∑ p ∈ A, f p := by
    change _ = ∑ p ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), uTerm p.1 * vTerm p.2
    rw [Finset.sum_product, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  have hP_2K : ∑ M ∈ Finset.range (2 * K + 1), ∑ a ∈ Finset.range (M + 1), uTerm a * vTerm (M - a) =
      ∑ p ∈ B_set, f p := by
    have hsig_eq : ∑ x ∈ (Finset.range (2 * K + 1)).sigma (fun M => Finset.range (M + 1)),
          uTerm x.2 * vTerm (x.1 - x.2) =
        ∑ M ∈ Finset.range (2 * K + 1), ∑ a ∈ Finset.range (M + 1), uTerm a * vTerm (M - a) := by
      simp only [Finset.sum_sigma']
    rw [← hsig_eq]
    refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) (fun x hx => ?_)
      (fun x1 hx1 x2 hx2 he => ?_) (fun p hp => ?_) (fun _ _ => rfl)
    · simp only [B_set, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product] at hx ⊢
      omega
    · simp only [Finset.mem_sigma, Finset.mem_range] at hx1 hx2
      cases x1 with | mk M1 a1 => cases x2 with | mk M2 a2 =>
      dsimp only at hx1 hx2 he
      have h1' : a1 = a2 := congrArg Prod.fst he
      have h2' : M1 - a1 = M2 - a2 := congrArg Prod.snd he
      subst h1'; have hM : M1 = M2 := by omega
      subst hM; rfl
    · cases p with | mk a b =>
      simp only [B_set, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨a + b, a⟩, by dsimp only; omega, by simp⟩
  have hdiff_eq : (∑ p ∈ A, f p) - (∑ p ∈ B_set, f p) = -(∑ p ∈ B_set \ A, f p) := by
    rw [← Finset.sum_sdiff hAB, sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub]
  rw [hSuv, hP_2K, hdiff_eq]
  have hnorm_neg : opNorm (-(∑ p ∈ B_set \ A, f p)) = opNorm (∑ p ∈ B_set \ A, f p) := by
    have hsm := opNorm_real_smul (-1 : ℝ) (∑ p ∈ B_set \ A, f p)
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, abs_neg, abs_one, one_mul] at hsm
    exact hsm
  rw [hnorm_neg]
  let S_hi : Finset ℕ := Finset.range (2 * K + 1) \ Finset.range (K + 1)
  have hsub_u : B_set \ A ⊆
      (S_hi ×ˢ Finset.range (2 * K + 1)) ∪ (Finset.range (2 * K + 1) ×ˢ S_hi) := fun p hp => by
    simp only [A, B_set, S_hi, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_union] at hp ⊢
    by_cases h1 : p.1 < K + 1
    · right; exact ⟨by omega, by omega, by omega⟩
    · left; exact ⟨⟨by omega, h1⟩, by omega⟩
  have hsubK : Finset.range (K + 1) ⊆ Finset.range (2 * K + 1) := Finset.range_mono (by omega)
  have hFH_s : ∑ a ∈ S_hi, c_u ^ a / (a.factorial : ℝ) =
      (∑ a ∈ Finset.range (2 * K + 1), c_u ^ a / (a.factorial : ℝ)) -
      (∑ a ∈ Finset.range (K + 1), c_u ^ a / (a.factorial : ℝ)) :=
    eq_sub_of_add_eq (Finset.sum_sdiff hsubK (f := fun a => c_u ^ a / (a.factorial : ℝ)))
  have hF0_s : ∑ b ∈ S_hi, c_v ^ b / (b.factorial : ℝ) =
      (∑ b ∈ Finset.range (2 * K + 1), c_v ^ b / (b.factorial : ℝ)) -
      (∑ b ∈ Finset.range (K + 1), c_v ^ b / (b.factorial : ℝ)) :=
    eq_sub_of_add_eq (Finset.sum_sdiff hsubK (f := fun b => c_v ^ b / (b.factorial : ℝ)))
  have h1n : 0 ≤ ∑ a ∈ S_hi, c_u ^ a / (a.factorial : ℝ) := Finset.sum_nonneg fun a _ => huF_nn a
  have h2n : 0 ≤ ∑ b ∈ S_hi, c_v ^ b / (b.factorial : ℝ) := Finset.sum_nonneg fun b _ => hvF_nn b
  calc opNorm (∑ p ∈ B_set \ A, f p)
      ≤ ∑ p ∈ B_set \ A, opNorm (f p) := opNorm_sum_le (B_set \ A) f
    _ ≤ ∑ p ∈ B_set \ A, g p := Finset.sum_le_sum fun p _ =>
        (opNorm_mul_le _ _).trans (mul_le_mul (hu_bd p.1) (hv_bd p.2) (opNorm_nonneg _) (huF_nn p.1))
    _ ≤ ∑ p ∈ (S_hi ×ˢ Finset.range (2 * K + 1)) ∪ (Finset.range (2 * K + 1) ×ˢ S_hi), g p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun p _ _ => hg_nn p
    _ ≤ (∑ p ∈ S_hi ×ˢ Finset.range (2 * K + 1), g p) +
        (∑ p ∈ Finset.range (2 * K + 1) ×ˢ S_hi, g p) := by
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hg_nn p)
    _ = (∑ a ∈ S_hi, c_u ^ a / (a.factorial : ℝ)) * (∑ b ∈ Finset.range (2 * K + 1), c_v ^ b / (b.factorial : ℝ)) +
        (∑ a ∈ Finset.range (2 * K + 1), c_u ^ a / (a.factorial : ℝ)) * (∑ b ∈ S_hi, c_v ^ b / (b.factorial : ℝ)) := by
        simp only [g, Finset.sum_product, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (∑ a ∈ S_hi, c_u ^ a / (a.factorial : ℝ)) * Real.exp c_v +
        Real.exp c_u * (∑ b ∈ S_hi, c_v ^ b / (b.factorial : ℝ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hcv (2 * K + 1)) h1n)
          (mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg hcu (2 * K + 1)) h2n)
    _ = _ := by rw [hFH_s, hF0_s]

private lemma boltzmann_cauchy_approx {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H_op H0 V : Matrix ι ι ℂ) (hH : H_op.IsHermitian) (hH0 : H0.IsHermitian)
    (hdecomp : H0 + V = H_op) (t : ℝ) (ht_pos : 0 < t) (Q_U : ℕ) :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, Q_U ≤ N ∧
      opNorm (boltzmannOp H_op t * boltzmannOp H0 (-t) -
        ∑ M ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (M + 1),
          ((t ^ M : ℝ) : ℂ) • bigradedC (fun r => ((r.factorial : ℂ)⁻¹) • nestedAd H0 r V) M q) ≤ δ := by
  intro δ hδ
  let W : ℕ → Matrix ι ι ℂ := fun r => ((r.factorial : ℂ)⁻¹) • nestedAd H0 r V
  let uTerm : ℕ → Matrix ι ι ℂ := fun a => ((a.factorial : ℂ)⁻¹) • (((-t : ℝ) : ℂ) • H_op) ^ a
  let vTerm : ℕ → Matrix ι ι ℂ := fun b => ((b.factorial : ℂ)⁻¹) • (((t : ℝ) : ℂ) • H0) ^ b
  have hP_eq_uv : ∀ M : ℕ,
      ∑ q ∈ Finset.range (M + 1), ((t ^ M : ℝ) : ℂ) • bigradedC W M q =
      ∑ a ∈ Finset.range (M + 1), uTerm a * vTerm (M - a) := fun M => by
    rw [← Finset.smul_sum, bigradedC_tot_eq_cauchy H_op H0 V hdecomp M, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haM : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    simp only [uTerm, vTerm, smul_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    have ht_pow : (t ^ M : ℝ) = t ^ a * t ^ (M - a) := by
      rw [← pow_add, Nat.add_sub_cancel' haM]
    rw [ht_pow]; push_cast
    rw [show (-(t : ℂ)) ^ a = (-1 : ℂ) ^ a * (t : ℂ) ^ a by rw [← mul_pow]; congr 1; ring]
    ring
  have htH_nn : 0 ≤ t * opNorm H_op := mul_nonneg ht_pos.le (opNorm_nonneg _)
  have ht0_nn : 0 ≤ t * opNorm H0 := mul_nonneg ht_pos.le (opNorm_nonneg _)
  have hu_bd : ∀ a : ℕ, opNorm (uTerm a) ≤ (t * opNorm H_op) ^ a / (a.factorial : ℝ) := fun a => by
    have hpa : opNorm ((((-t : ℝ) : ℂ) • H_op) ^ a) ≤ (t * opNorm H_op) ^ a := by
      induction a with
      | zero => simp [opNorm_one_le]
      | succ a ih =>
        rw [pow_succ, pow_succ]
        refine (opNorm_mul_le _ _).trans (mul_le_mul ih ?_ (opNorm_nonneg _) (pow_nonneg htH_nn a))
        rw [opNorm_real_smul, abs_neg, _root_.abs_of_nonneg ht_pos.le]
    rw [opNorm_smul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hpa (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by ring)
  have hv_bd : ∀ b : ℕ, opNorm (vTerm b) ≤ (t * opNorm H0) ^ b / (b.factorial : ℝ) := fun b => by
    have hpb : opNorm ((((t : ℝ) : ℂ) • H0) ^ b) ≤ (t * opNorm H0) ^ b := by
      induction b with
      | zero => simp [opNorm_one_le]
      | succ b ih =>
        rw [pow_succ, pow_succ]
        refine (opNorm_mul_le _ _).trans (mul_le_mul ih ?_ (opNorm_nonneg _) (pow_nonneg ht0_nn b))
        rw [opNorm_real_smul, _root_.abs_of_nonneg ht_pos.le]
    rw [opNorm_smul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hpb (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by ring)
  let S_u : ℕ → Matrix ι ι ℂ := fun K => ∑ a ∈ Finset.range (K + 1), uTerm a
  let S_v : ℕ → Matrix ι ι ℂ := fun K => ∑ b ∈ Finset.range (K + 1), vTerm b
  let F_H : ℕ → ℝ := fun K => ∑ a ∈ Finset.range (K + 1), (t * opNorm H_op) ^ a / (a.factorial : ℝ)
  let F_0 : ℕ → ℝ := fun K => ∑ b ∈ Finset.range (K + 1), (t * opNorm H0) ^ b / (b.factorial : ℝ)
  have hu_lim : Tendsto (fun K => opNorm (boltzmannOp H_op t - S_u K)) atTop (nhds 0) :=
    boltzmann_series_tendsto H_op hH t
  have hv_lim : Tendsto (fun K => opNorm (boltzmannOp H0 (-t) - S_v K)) atTop (nhds 0) := by
    simpa [S_v, vTerm] using boltzmann_series_tendsto H0 hH0 (-t)
  have hFH_lim : Tendsto F_H atTop (nhds (Real.exp (t * opNorm H_op))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ℝ (t * opNorm H_op)).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
  have hF0_lim : Tendsto F_0 atTop (nhds (Real.exp (t * opNorm H0))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ℝ (t * opNorm H0)).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
  have htot_lim : Tendsto (fun K =>
      opNorm (boltzmannOp H_op t - S_u K) * opNorm (boltzmannOp H0 (-t)) +
      Real.exp (t * opNorm H_op) * opNorm (boltzmannOp H0 (-t) - S_v K) +
      ((F_H (2 * K) - F_H K) * Real.exp (t * opNorm H0) +
       Real.exp (t * opNorm H_op) * (F_0 (2 * K) - F_0 K))) atTop (nhds 0) := by
    have ht1 := hu_lim.mul_const (opNorm (boltzmannOp H0 (-t)))
    have ht2 := hv_lim.const_mul (Real.exp (t * opNorm H_op))
    have h2K : Tendsto (fun K : ℕ => 2 * K) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
    have ht3 := ((hFH_lim.comp h2K).sub hFH_lim).mul_const (Real.exp (t * opNorm H0))
    have ht4 := ((hF0_lim.comp h2K).sub hF0_lim).const_mul (Real.exp (t * opNorm H_op))
    simpa [Function.comp_def] using (ht1.add ht2).add (ht3.add ht4)
  obtain ⟨K0, hK0⟩ := (Metric.tendsto_atTop.mp htot_lim) δ hδ
  let K := max K0 Q_U
  refine ⟨2 * K, by omega, ?_⟩
  have hSu_le : opNorm (S_u K) ≤ Real.exp (t * opNorm H_op) :=
    (opNorm_sum_le (Finset.range (K + 1)) uTerm).trans
      ((Finset.sum_le_sum fun a _ => hu_bd a).trans (Real.sum_le_exp_of_nonneg htH_nn (K + 1)))
  have hG_split : boltzmannOp H_op t * boltzmannOp H0 (-t) -
      ∑ M ∈ Finset.range (2 * K + 1), ∑ q ∈ Finset.range (M + 1), ((t ^ M : ℝ) : ℂ) • bigradedC W M q =
      ((boltzmannOp H_op t - S_u K) * boltzmannOp H0 (-t)) +
      (S_u K * (boltzmannOp H0 (-t) - S_v K)) +
      (S_u K * S_v K - ∑ M ∈ Finset.range (2 * K + 1), ∑ q ∈ Finset.range (M + 1),
        ((t ^ M : ℝ) : ℂ) • bigradedC W M q) := by
    simp only [sub_mul, mul_sub]
    rw [sub_add_sub_cancel, sub_add_sub_cancel]
  rw [hG_split]
  have hbd_all := (opNorm_add_le (((boltzmannOp H_op t - S_u K) * boltzmannOp H0 (-t)) + (S_u K * (boltzmannOp H0 (-t) - S_v K)))
    (S_u K * S_v K - ∑ M ∈ Finset.range (2 * K + 1), ∑ q ∈ Finset.range (M + 1), ((t ^ M : ℝ) : ℂ) • bigradedC W M q)).trans
    (add_le_add_right (opNorm_add_le ((boltzmannOp H_op t - S_u K) * boltzmannOp H0 (-t)) (S_u K * (boltzmannOp H0 (-t) - S_v K))) _)
  have h1 := opNorm_mul_le (boltzmannOp H_op t - S_u K) (boltzmannOp H0 (-t))
  have h2 := (opNorm_mul_le (S_u K) (boltzmannOp H0 (-t) - S_v K)).trans
    (mul_le_mul_of_nonneg_right hSu_le (opNorm_nonneg _))
  have h3 : opNorm (S_u K * S_v K - ∑ M ∈ Finset.range (2 * K + 1), ∑ q ∈ Finset.range (M + 1),
        ((t ^ M : ℝ) : ℂ) • bigradedC W M q) ≤
      (F_H (2 * K) - F_H K) * Real.exp (t * opNorm H0) +
      Real.exp (t * opNorm H_op) * (F_0 (2 * K) - F_0 K) := by
    rw [Finset.sum_congr rfl fun M _ => hP_eq_uv M]
    exact cauchy_prod_tail_le uTerm vTerm (t * opNorm H_op) (t * opNorm H0) htH_nn ht0_nn hu_bd hv_bd K
  have hsmall_K := hK0 K (le_max_left _ _)
  rw [Real.dist_eq, sub_zero] at hsmall_K
  exact (hbd_all.trans (add_le_add (add_le_add h1 h2) h3)).trans
    ((le_abs_self _).trans hsmall_K.le)

set_option maxHeartbeats 3200000 in
/-- **Proposition 2(2)** (`prop:isit_term_count`, item 2):
    High-temperature bounded-degree term-count area law for `0 < α < 1 / 2`. -/
theorem prop_term_count_high_temp {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ g : ℝ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ,
      (∀ β B d k Δ J, 0 ≤ β → 2 ≤ d → 1 ≤ k → 1 ≤ Δ → 0 < J → 0 ≤ g β B d k Δ J) ∧
      ∀ (n m d k Δ : ℕ) (H : LocalHamiltonian n m d k) (L : Finset (Fin n)) (J β : ℝ),
        1 ≤ Δ → 0 < J →
        (∀ v : Fin n, (Finset.univ.filter fun ℓ : Fin m => v ∈ H.support ℓ).card ≤ Δ) →
        (∀ ℓ : Fin m, opNorm (H.localTerm ℓ) ≤ J) →
        0 ≤ β → β < 1 / (8 * (k : ℝ) * (Δ : ℝ) * J) →
        purifiedRenyi (H.bipartOp L) β α ≤ g β (H.crossingSet L).card d k Δ J := by
  -- Define the explicit topology-independent shell-Hölder bound `g(β, B, d, k, Δ, J)`!
  let Q0_fn : ℝ → ℕ → ℝ → ℕ := fun β B J => max 1 (Nat.ceil (4 * Real.exp 1 * β * (B : ℝ) * J))
  let Q_fn : ℝ → ℕ → ℝ → ℕ → ℕ := fun β B J j => Q0_fn β B J + j
  let U_fn : ℝ → ℕ → ℝ → ℕ → ℕ := fun β B J j =>
    Q0_fn β B J + Nat.ceil ((2 / α) * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ))
  let M_fn : ℝ → ℕ → ℕ → ℕ → ℝ → ℕ → ℕ := fun β B d k J j =>
    let Q := Q_fn β B J j
    let U := U_fn β B J j
    1 + (Q + U + 1) * (Q + 1) * (max 1 (B * d ^ (2 * (k / 2)))) ^ Q * Nat.choose (U + 3 * Q) (2 * Q)
  let eps_fn : ℝ → ℕ → ℝ → ℕ → ℝ := fun β B J j =>
    let μ := 2 * β * (B : ℝ) * J
    let Q := Q_fn β B J j
    let U := U_fn β B J j
    4 * (Real.exp 1 * μ / (Q : ℝ)) ^ Q + Real.exp μ * (1 / 2 : ℝ) ^ U
  let a_fn : ℝ → ℕ → ℕ → ℕ → ℝ → ℕ → ℝ := fun β B d k J j =>
    (M_fn β B d k J (j + 1) : ℝ) ^ (1 - α) *
      ((eps_fn β B J j) ^ 2 * Real.exp (β * (B : ℝ) * J)) ^ α
  let g_fn : ℝ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ := fun β B d k _ J =>
    if β = 0 ∨ k ≤ 1 ∨ B = 0 then 0
    else Real.log ((M_fn β B d k J 0 : ℝ) ^ (1 - α) + ∑' j : ℕ, a_fn β B d k J j) / (1 - α)
  refine ⟨g_fn, ?_, ?_⟩
  · -- Nonnegativity of `g_fn`
    intro β B d k Δ J hβ hd hk hΔ hJ
    unfold g_fn; split_ifs with hc
    · exact le_rfl
    · refine div_nonneg (Real.log_nonneg ?_) (by linarith)
      have hM0 : (1 : ℝ) ≤ (M_fn β B d k J 0 : ℝ) := by
        simp only [M_fn]; exact_mod_cast (by omega : 1 ≤ 1 + _)
      have h1 : (1 : ℝ) ≤ (M_fn β B d k J 0 : ℝ) ^ (1 - α) :=
        Real.one_le_rpow hM0 (by linarith)
      have h2 : 0 ≤ ∑' j : ℕ, a_fn β B d k J j :=
        tsum_nonneg fun j => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) _)
      linarith
  · -- Main bound for any `k`-local bounded-degree `H` with `0 ≤ β < 1/(8 k Δ J)`.
    intro n m d k Δ H L J β hΔ hJ hdeg hnorm hβ hβ_lt
    haveI : Nonempty (SubSpace H.siteDim L) := instNonemptySubSpace H.siteDim (fun v => (H.siteDim_bounds v).1) L
    haveI : Nonempty (SubSpace H.siteDim Lᶜ) := instNonemptySubSpace H.siteDim (fun v => (H.siteDim_bounds v).1) Lᶜ
    set B := (H.crossingSet L).card
    unfold g_fn
    by_cases htriv : β = 0 ∨ k ≤ 1 ∨ B = 0
    · rw [if_pos htriv]
      -- In all three trivial cases (`β = 0`, `k = 1`, or `B = 0`), `H.crossingOp L = 0` or `β = 0`,
      -- so `A_β = A_L ⊗ₖ A_R` has rank 1, hence `S_α = 0`!
      have hV0_or_β0 : β = 0 ∨ H.crossingOp L = 0 := by
        rcases htriv with rfl | hk1 | hB0
        · exact Or.inl rfl
        · right; have he : H.crossingSet L = ∅ := by
            ext ℓ; simp only [LocalHamiltonian.crossingSet, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.not_mem_empty, iff_false]
            rintro ⟨⟨v1, hv1⟩, ⟨v2, hv2⟩⟩
            have hne : v1 ≠ v2 := fun he => (Finset.mem_compl.mp (Finset.mem_inter.mp hv2).2) (he ▸ (Finset.mem_inter.mp hv1).2)
            have h2 : 2 ≤ (H.support ℓ).card := Finset.one_lt_card.mpr
              ⟨v1, (Finset.mem_inter.mp hv1).1, v2, (Finset.mem_inter.mp hv2).1, hne⟩
            have := (H.support_card ℓ).2; omega
          simp [LocalHamiltonian.crossingOp, he]
        · right; simp [LocalHamiltonian.crossingOp, Finset.card_eq_zero.mp hB0]
      have hD1 : ∃ D : TensorDecomp (A_beta (H.bipartOp L) β), D.q ≤ 1 := by
        rcases hV0_or_β0 with rfl | hV0
        · refine ⟨⟨1, fun _ => 1, fun _ => 1, ?_⟩, le_rfl⟩
          simp [A_beta, zero_div, boltzmannOp_zero, Matrix.one_kronecker_one]
        · let T := H.canonicalDecomp L
          refine ⟨⟨1, fun _ => boltzmannOp T.KL (β / 2), fun _ => boltzmannOp T.KR (β / 2), ?_⟩, le_rfl⟩
          have heq : H.bipartOp L = decoupledOp T.KL T.KR := by
            have := T.eq_sum; change decoupledOp T.KL T.KR + H.crossingOp L = H.bipartOp L at this
            rw [hV0, add_zero] at this; exact this.symm
          simp [A_beta, heq, decoupledOp, boltzmannOp_kronecker_sum]
      obtain ⟨D1, hD1_q⟩ := hD1
      obtain ⟨S, hSc, hSs⟩ := card_pos_eigs_le_tensorDecomp (H.bipartOp_isHermitian L) β D1
      have hlog0 : Real.log (S.card : ℝ) ≤ 0 := by
        have : S.card ≤ 1 := hSc.trans hD1_q
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h0 | h1
        · simp [h0]
        · simp [h1]
      exact (renyiEntropy_le_log_support_card hα0
        (purifiedMarginalLL_eigs_nonneg (H.bipartOp_isHermitian L) β)
        (purifiedMarginalLL_eigs_sum (H.bipartOp_isHermitian L) β) hSs).trans hlog0
    · rw [if_neg htriv]
      push_neg at htriv
      obtain ⟨hβ_ne, hk_gt1, hB_ne⟩ := htriv
      have hβ_pos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ_ne)
      have hk2 : 2 ≤ k := by omega
      have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr hB_ne
      set t := β / 2
      have ht_pos : 0 < t := div_pos hβ_pos (by norm_num)
      let T := H.canonicalDecomp L
      set H0 := decoupledOp T.KL T.KR
      set V := H.crossingOp L
      set C0 := 2 * ((k - 1 : ℕ) : ℝ) * (Δ : ℝ) * J
      set μ := 2 * β * (B : ℝ) * J
      have hC0_nn : 0 ≤ C0 := by positivity
      have hsmall : 2 * t * C0 ≤ 1 / 4 := by
        have h1 : β * (8 * (k : ℝ) * (Δ : ℝ) * J) < 1 := (lt_div_iff₀ (by positivity)).mp hβ_lt
        have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        have hmul_k : β * ((k - 1 : ℕ) : ℝ) * ((Δ : ℝ) * J) ≤ β * (k : ℝ) * ((Δ : ℝ) * J) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le hβ) (by positivity)
        have hlhs : 2 * t * C0 = 2 * (β * ((k - 1 : ℕ) : ℝ) * ((Δ : ℝ) * J)) := by
          simp only [t, C0]; ring
        linarith
      -- Define `W r = (1/r!) • ad_{H0}^r (V)`.
      let W : ℕ → Matrix (SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ)
          (SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ) ℂ :=
        fun r => ((r.factorial : ℂ)⁻¹) • nestedAd H0 r V
      have hW_norm : ∀ r : ℕ, opNorm (W r) ≤ ((B : ℝ) * J) * ((r + 1 : ℕ) : ℝ) * C0 ^ r := by
        intro r
        have hreind : ∀ (p : ℕ) (M : Matrix (FullSpace H.siteDim) (FullSpace H.siteDim) ℂ),
            Matrix.reindex (splitSpaceEquiv H.siteDim L) (splitSpaceEquiv H.siteDim L)
              (nestedAd (∑ ℓ ∈ (H.crossingSet L)ᶜ, H.term ℓ) p M) =
            nestedAd H0 p (Matrix.reindex (splitSpaceEquiv H.siteDim L) (splitSpaceEquiv H.siteDim L) M) := by
          intro p; induction p with
          | zero => intro _; rfl
          | succ p ih =>
            intro M
            have hH0_eq : Matrix.reindex (splitSpaceEquiv H.siteDim L) (splitSpaceEquiv H.siteDim L)
                (∑ ℓ ∈ (H.crossingSet L)ᶜ, H.term ℓ) = H0 := by
              have htot : H.bipartOp L = ∑ ℓ' : Fin m, H.bipartTerm L ℓ' := by
                ext a b; simp [LocalHamiltonian.bipartOp, LocalHamiltonian.fullOp,
                  LocalHamiltonian.bipartTerm, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply]
              have hsplit := Finset.sum_add_sum_compl (H.crossingSet L) (fun ℓ' => H.bipartTerm L ℓ')
              have heq : H0 + ∑ ℓ' ∈ H.crossingSet L, H.bipartTerm L ℓ' =
                  ∑ ℓ' : Fin m, H.bipartTerm L ℓ' := T.eq_sum.trans htot
              have hH0_s : H0 = ∑ ℓ' ∈ (H.crossingSet L)ᶜ, H.bipartTerm L ℓ' := by
                exact add_right_cancel (heq.trans (hsplit.symm.trans (add_comm _ _)))
              rw [hH0_s]; ext a b
              simp [LocalHamiltonian.bipartTerm, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply]
            have hstep : ∀ A B : Matrix (FullSpace H.siteDim) (FullSpace H.siteDim) ℂ,
                Matrix.reindex (splitSpaceEquiv H.siteDim L) (splitSpaceEquiv H.siteDim L) (adOp A B) =
                adOp (Matrix.reindex (splitSpaceEquiv H.siteDim L) (splitSpaceEquiv H.siteDim L) A)
                     (Matrix.reindex (splitSpaceEquiv H.siteDim L) (splitSpaceEquiv H.siteDim L) B) := by
              intro A B
              simp only [adOp, reindex_mul_reindex]
              ext a b; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
            change Matrix.reindex (splitSpaceEquiv H.siteDim L) (splitSpaceEquiv H.siteDim L)
                (adOp (∑ ℓ ∈ (H.crossingSet L)ᶜ, H.term ℓ) (nestedAd (∑ ℓ ∈ (H.crossingSet L)ᶜ, H.term ℓ) p M)) =
                adOp H0 (nestedAd H0 p (Matrix.reindex (splitSpaceEquiv H.siteDim L) (splitSpaceEquiv H.siteDim L) M))
            rw [hstep, hH0_eq, ih M]
        have hsum_V : V = ∑ ℓ ∈ H.crossingSet L, H.bipartTerm L ℓ := rfl
        have hW_eq : W r = ((r.factorial : ℂ)⁻¹) • ∑ ℓ ∈ H.crossingSet L,
            Matrix.reindex (splitSpaceEquiv H.siteDim L) (splitSpaceEquiv H.siteDim L)
              (nestedAd (∑ ℓ' ∈ (H.crossingSet L)ᶜ, H.term ℓ') r (H.term ℓ)) := by
          simp only [W, hsum_V, nestedAd_sum_right]
          congr 1; refine Finset.sum_congr rfl fun ℓ _ => (hreind r (H.term ℓ)).symm
        rw [hW_eq, opNorm_smul, norm_inv, Complex.norm_natCast]
        have hsum_op : ∀ (s : Finset (Fin m))
            (f : Fin m → Matrix (SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ)
              (SubSpace H.siteDim L × SubSpace H.siteDim Lᶜ) ℂ),
            opNorm (∑ ℓ ∈ s, f ℓ) ≤ ∑ ℓ ∈ s, opNorm (f ℓ) := fun s f => by
          induction s using Finset.induction_on with
          | empty => simp [opNorm_zero]
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact (opNorm_add_le _ _).trans (add_le_add_left ih _)
        calc (r.factorial : ℝ)⁻¹ * opNorm (∑ ℓ ∈ H.crossingSet L,
                Matrix.reindex (splitSpaceEquiv H.siteDim L) (splitSpaceEquiv H.siteDim L)
                  (nestedAd (∑ ℓ' ∈ (H.crossingSet L)ᶜ, H.term ℓ') r (H.term ℓ)))
            ≤ (r.factorial : ℝ)⁻¹ * ∑ ℓ ∈ H.crossingSet L,
                opNorm (Matrix.reindex (splitSpaceEquiv H.siteDim L) (splitSpaceEquiv H.siteDim L)
                  (nestedAd (∑ ℓ' ∈ (H.crossingSet L)ᶜ, H.term ℓ') r (H.term ℓ))) :=
                mul_le_mul_of_nonneg_left (hsum_op _ _) (by positivity)
          _ ≤ (r.factorial : ℝ)⁻¹ * ∑ _ℓ ∈ H.crossingSet L,
                ((r + 1).factorial : ℝ) * J * C0 ^ r := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => ?_) (by positivity)
                rw [opNorm_reindex]
                exact nestedAd_term_opNorm_le H L hk2 hΔ hJ hdeg hnorm ℓ r
          _ = ((B : ℝ) * J) * ((r + 1 : ℕ) : ℝ) * C0 ^ r := by
                simp only [B, Finset.sum_const, nsmul_eq_mul]
                have hfac : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
                  rw [Nat.factorial_succ]; push_cast; rfl
                rw [hfac]; field_simp [show (r.factorial : ℝ) ≠ 0 by positivity]; ring
      have hW_rank : ∀ r : ℕ, ∃ D : TensorDecomp (W r), D.q ≤ (B * d ^ (2 * (k / 2))) * (r + 1) := by
        intro r
        have hterm : ∀ ℓ ∈ H.crossingSet L,
            ∃ D : TensorDecomp (nestedAd H0 r (H.bipartTerm L ℓ)),
              D.q ≤ d ^ (2 * (k / 2)) * (r + 1) := by
          intro ℓ _
          obtain ⟨D0, hD0_q, _⟩ := term_tensorDecomp_small_left H L ℓ
          have hexp : nestedAd H0 r (H.bipartTerm L ℓ) =
              ∑ u : Fin D0.q, ∑ a : Fin (r + 1),
                ((Nat.choose r a.1 : ℝ) : ℂ) • (nestedAd T.KL a.1 (D0.A u) ⊗ₖ nestedAd T.KR (r - a.1) (D0.B u)) := by
            conv_lhs => rw [D0.eq_sum]
            rw [nestedAd_sum_right]
            exact Finset.sum_congr rfl fun u _ => nestedAd_decoupled_decomp T.KL T.KR r (D0.A u) (D0.B u)
          refine ⟨⟨D0.q * (r + 1),
            fun idx => let p := (finProdFinEquiv (m := D0.q) (n := r + 1)).symm idx
              ((Nat.choose r p.2.1 : ℝ) : ℂ) • nestedAd T.KL p.2.1 (D0.A p.1),
            fun idx => let p := (finProdFinEquiv (m := D0.q) (n := r + 1)).symm idx
              nestedAd T.KR (r - p.2.1) (D0.B p.1), ?_⟩,
            Nat.mul_le_mul_right _ hD0_q⟩
          rw [hexp, ← Fintype.sum_prod_type (f := fun p : Fin D0.q × Fin (r + 1) =>
            ((Nat.choose r p.2.1 : ℝ) : ℂ) • (nestedAd T.KL p.2.1 (D0.A p.1) ⊗ₖ nestedAd T.KR (r - p.2.1) (D0.B p.1)))]
          refine ((finProdFinEquiv (m := D0.q) (n := r + 1)).symm.sum_comp _).symm.trans ?_
          refine Finset.sum_congr rfl fun idx _ => ?_
          ext ⟨iL, iR⟩ ⟨jL, jR⟩; simp [Matrix.kroneckerMap_apply, mul_assoc]
        have hsum_d : ∀ s : Finset (Fin m), s ⊆ H.crossingSet L →
            ∃ Ds : TensorDecomp (∑ ℓ ∈ s, nestedAd H0 r (H.bipartTerm L ℓ)),
              Ds.q ≤ s.card * (d ^ (2 * (k / 2)) * (r + 1)) := by
          intro s hs; induction s using Finset.induction_on with
          | empty => exact ⟨⟨0, Fin.elim0, Fin.elim0, by simp⟩, by simp⟩
          | @insert a s ha ih =>
            obtain ⟨Da, hDa⟩ := hterm a (hs (Finset.mem_insert_self a s))
            obtain ⟨Ds, hDs⟩ := ih (fun x hx => hs (Finset.mem_insert_of_mem hx))
            refine ⟨(Da.add Ds).cast (Finset.sum_insert ha).symm, ?_⟩
            dsimp only [TensorDecomp.cast, TensorDecomp.add]
            rw [Finset.card_insert_of_not_mem ha, add_mul, one_mul, add_comm]
            exact Nat.add_le_add hDs hDa
        obtain ⟨Ds, hDs⟩ := hsum_d (H.crossingSet L) Finset.Subset.rfl
        have hWeq : ((r.factorial : ℂ)⁻¹) • ∑ ℓ ∈ H.crossingSet L, nestedAd H0 r (H.bipartTerm L ℓ) = W r := by
          dsimp only [W, V, LocalHamiltonian.crossingOp]
          rw [nestedAd_sum_right]
        refine ⟨(Ds.smul ((r.factorial : ℂ)⁻¹)).cast hWeq, ?_⟩
        dsimp only [TensorDecomp.cast, TensorDecomp.smul]
        exact hDs.trans_eq (by simp only [B, mul_assoc])
      -- Bigraded norm & rank bounds on `bigradedC W M q`.
      have hC_norm : ∀ M q : ℕ, q ≤ M →
          t ^ M * opNorm (bigradedC W M q) ≤ (μ ^ q / (q.factorial : ℝ)) * (1 / 2 : ℝ) ^ (M - q) := by
        intro M q hqM
        have := bigradedC_norm_bound W (B_val := (B : ℝ) * J) (C0 := C0) (t := t)
          (by positivity) hC0_nn ht_pos.le hsmall hW_norm M q hqM
        simpa [μ, t, show 4 * (β / 2) * ((B : ℝ) * J) = 2 * β * (B : ℝ) * J by ring] using this
      have hC_rank : ∀ M q : ℕ,
          ∃ D : TensorDecomp (bigradedC W M q),
            D.q ≤ if q = 0 then (if M = 0 then 1 else 0)
                  else if M < q then 0
                  else (B * d ^ (2 * (k / 2))) ^ q * Nat.choose (M + q - 1) (2 * q - 1) :=
        bigradedC_decomp_card W (B * d ^ (2 * (k / 2))) hW_rank
      -- Finite-sum approximation `S (Q, U) = (∑_{M=0}^{Q+U} ∑_{q=0}^{min M Q} t^M C_{M,q}) * A_β(H_0)`
      -- obeys `opNorm (G(t) - P_{Q,U}) ≤ eps_fn β B J j` and `rank ≤ M_fn β B d k J j`!
      -- Apply `eckart_young_tail` + shell Hölder inequality + convergence of `∑' j, a_fn j`!
      have htail_bound : ∀ j : ℕ,
          ∃ S_top : Finset (SubSpace H.siteDim L × SubSpace H.siteDim L),
            S_top.card ≤ M_fn β B d k J j ∧
            ∑ i ∈ S_topᶜ, (purifiedMarginalLL_isHermitian (H.bipartOp L) β).eigenvalues i ≤
              (eps_fn β B J j) ^ 2 * Real.exp (β * (B : ℝ) * J) := by
        intro j
        set Q := Q_fn β B J j
        set U := U_fn β B J j
        let P_QU := ∑ M ∈ Finset.range (Q + U + 1),
          ∑ q ∈ Finset.range (min M Q + 1), ((t ^ M : ℝ) : ℂ) • bigradedC W M q
        -- 1. Build `TensorDecomp` of `P_QU` of length `≤ M_fn β B d k J j`.
        have hP_decomp : ∃ D : TensorDecomp P_QU, D.q ≤ M_fn β B d k J j := by
          have hinner : ∀ M ∈ Finset.range (Q + U + 1), ∀ q ∈ Finset.range (min M Q + 1),
              ∃ D : TensorDecomp (((t ^ M : ℝ) : ℂ) • bigradedC W M q),
                D.q ≤ (if M = 0 ∧ q = 0 then 1 else 0) +
                  (max 1 (B * d ^ (2 * (k / 2)))) ^ Q * Nat.choose (U + 3 * Q) (2 * Q) := fun M hM q hq => by
            obtain ⟨D, hDq⟩ := hC_rank M q
            refine ⟨D.smul ((t ^ M : ℝ) : ℂ), hDq.trans ?_⟩
            by_cases hq0 : q = 0
            · subst hq0; by_cases hM0 : M = 0 <;> simp [hM0]
            · simp only [hq0, if_false, and_false]
              by_cases hlt : M < q
              · simp [hlt]
              · simp only [hlt, if_false, zero_add]
                have hq_le : q ≤ Q := by have := Finset.mem_range.mp hq; omega
                have hM_le : M ≤ Q + U := by have := Finset.mem_range.mp hM; omega
                have hch_le : Nat.choose (M + q - 1) (2 * q - 1) ≤ Nat.choose (U + 3 * Q) (2 * Q) := by
                  -- `C(n, k) ≤ C(n + d, k + d)` and `C(n, k) ≤ C(n + 1, k)`!
                  have hdiag : ∀ n k d' : ℕ, Nat.choose n k ≤ Nat.choose (n + d') (k + d') := fun n k d' => by
                    induction d' with
                    | zero => simp
                    | succ d' ih =>
                      refine ih.trans ?_
                      rw [show n + (d' + 1) = (n + d') + 1 by omega,
                          show k + (d' + 1) = (k + d') + 1 by omega,
                          Nat.choose_succ_succ]
                      omega
                  have hmono : ∀ n1 n2 k : ℕ, n1 ≤ n2 → Nat.choose n1 k ≤ Nat.choose n2 k := fun n1 n2 k h => by
                    induction h with
                    | refl => rfl
                    | step _ ih => refine ih.trans (Nat.choose_le_succ _ _)
                  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
                  have h1 := hdiag (M + q - 1) (2 * q - 1) (2 * Q - (2 * q - 1))
                  rw [show 2 * q - 1 + (2 * Q - (2 * q - 1)) = 2 * Q by omega] at h1
                  refine h1.trans (hmono _ _ _ (by omega))
                exact Nat.mul_le_mul
                  ((Nat.pow_le_pow_left (le_max_right 1 _) q).trans (Nat.pow_le_pow_right (by omega) hq_le))
                  hch_le
          have hsum_all : ∀ (s : Finset ℕ), s ⊆ Finset.range (Q + U + 1) →
              ∃ D : TensorDecomp (∑ M ∈ s, ∑ q ∈ Finset.range (min M Q + 1), ((t ^ M : ℝ) : ℂ) • bigradedC W M q),
                D.q ≤ (if 0 ∈ s then 1 else 0) +
                  s.card * ((Q + 1) * ((max 1 (B * d ^ (2 * (k / 2)))) ^ Q * Nat.choose (U + 3 * Q) (2 * Q))) := by
            intro s hs; induction s using Finset.induction_on with
            | empty => exact ⟨⟨0, Fin.elim0, Fin.elim0, by simp⟩, by simp⟩
            | @insert M s hMs ih =>
              obtain ⟨Ds, hDs⟩ := ih (fun x hx => hs (Finset.mem_insert_of_mem hx))
              have hq_sum : ∀ (qs : Finset ℕ), qs ⊆ Finset.range (min M Q + 1) →
                  ∃ Dq : TensorDecomp (∑ q ∈ qs, ((t ^ M : ℝ) : ℂ) • bigradedC W M q),
                    Dq.q ≤ (if M = 0 ∧ 0 ∈ qs then 1 else 0) +
                      qs.card * ((max 1 (B * d ^ (2 * (k / 2)))) ^ Q * Nat.choose (U + 3 * Q) (2 * Q)) := by
                intro qs hqs; induction qs using Finset.induction_on with
                | empty => exact ⟨⟨0, Fin.elim0, Fin.elim0, by simp⟩, by simp⟩
                | @insert q qs hqs' ihq =>
                  obtain ⟨Dq1, hDq1⟩ := hinner M (hs (Finset.mem_insert_self M s)) q (hqs (Finset.mem_insert_self q qs))
                  obtain ⟨Dq2, hDq2⟩ := ihq (fun x hx => hqs (Finset.mem_insert_of_mem hx))
                  refine ⟨(Dq1.add Dq2).cast (Finset.sum_insert hqs').symm, ?_⟩
                  dsimp only [TensorDecomp.cast, TensorDecomp.add]
                  rw [Finset.card_insert_of_not_mem hqs', add_mul, one_mul]
                  have h0 : (if M = 0 ∧ q = 0 then 1 else 0) + (if M = 0 ∧ 0 ∈ qs then 1 else 0) =
                      if M = 0 ∧ 0 ∈ insert q qs then 1 else 0 := by
                    by_cases hM0 : M = 0 <;> by_cases hq0 : q = 0 <;> by_cases hin : 0 ∈ qs
                    · subst hq0; exact absurd hin hqs'
                    · simp [hM0, hq0, hin]
                    · simp [hM0, hq0, hin]
                    · simp [hM0, hq0, Ne.symm hq0, hin]
                    · simp [hM0, hq0, hin]
                    · simp [hM0, hq0, hin]
                    · simp [hM0, hq0, hin]
                    · simp [hM0, hq0, Ne.symm hq0, hin]
                  linarith
              obtain ⟨DM, hDM⟩ := hq_sum (Finset.range (min M Q + 1)) Finset.Subset.rfl
              refine ⟨(DM.add Ds).cast (Finset.sum_insert hMs).symm, ?_⟩
              dsimp only [TensorDecomp.cast, TensorDecomp.add]
              rw [Finset.card_insert_of_not_mem hMs, add_mul, one_mul]
              have h0 : (if M = 0 ∧ 0 ∈ Finset.range (min M Q + 1) then 1 else 0) + (if 0 ∈ s then 1 else 0) =
                  if 0 ∈ insert M s then 1 else 0 := by
                by_cases hM0 : M = 0 <;> by_cases hin : 0 ∈ s
                · subst hM0; exact absurd hin hMs
                · simp [hM0, hin]
                · simp [hM0, hin]
                · simp [hM0, Ne.symm hM0, hin]
              have hc : (Finset.range (min M Q + 1)).card ≤ Q + 1 := by rw [Finset.card_range]; omega
              have hmul := Nat.mul_le_mul_right ((max 1 (B * d ^ (2 * (k / 2)))) ^ Q * Nat.choose (U + 3 * Q) (2 * Q)) hc
              linarith
          obtain ⟨D, hD⟩ := hsum_all (Finset.range (Q + U + 1)) Finset.Subset.rfl
          rw [Finset.card_range] at hD
          refine ⟨D, hD.trans ?_⟩
          have h0m : (if (0 : ℕ) ∈ Finset.range (Q + U + 1) then 1 else 0) = 1 := by simp
          rw [h0m]
          change 1 + (Q + U + 1) * ((Q + 1) * ((max 1 (B * d ^ (2 * (k / 2)))) ^ Q * Nat.choose (U + 3 * Q) (2 * Q))) ≤
            1 + (Q + U + 1) * (Q + 1) * (max 1 (B * d ^ (2 * (k / 2)))) ^ Q * Nat.choose (U + 3 * Q) (2 * Q)
          apply le_of_eq; ring
        obtain ⟨DP, hDP_q⟩ := hP_decomp
        let DA0 : TensorDecomp (boltzmannOp T.KL t ⊗ₖ boltzmannOp T.KR t) :=
          ⟨1, fun _ => boltzmannOp T.KL t, fun _ => boltzmannOp T.KR t, by simp⟩
        let approx := P_QU * (boltzmannOp T.KL t ⊗ₖ boltzmannOp T.KR t)
        let Dapprox : TensorDecomp approx := DP.mul DA0
        have hDa_q : Dapprox.q ≤ M_fn β B d k J j := by
          change DP.q * 1 ≤ M_fn β B d k J j; rwa [mul_one]
        obtain ⟨S_top, hS_card, hS_tail⟩ := eckart_young_tail (H.bipartOp_isHermitian L) β approx Dapprox
        -- 2. Norm bound `opNorm (G(t) - P_QU) ≤ eps_fn β B J j` and `Z_β(H_0) / Z_β(H) ≤ exp(β B J)`.
        have hZ_ratio : Z_beta H0 β / Z_beta (H.bipartOp L) β ≤ Real.exp (β * (B : ℝ) * J) := by
          have hb := (bogoliubov_ineq T.hK0 (H.bipartOp_isHermitian L) T.hW T.eq_sum hβ).1
          have hb2 := (bogoliubov_ineq T.hK0 (H.bipartOp_isHermitian L) T.hW T.eq_sum hβ).2
          have hV_norm : opNorm V ≤ (B : ℝ) * J := by
            refine (H.opNorm_crossingOp_le L).trans ?_
            rw [H.crossingStrength_eq_sum_local L]
            calc ∑ ℓ ∈ H.crossingSet L, opNorm (H.localTerm ℓ)
                ≤ ∑ _ℓ ∈ H.crossingSet L, J := Finset.sum_le_sum fun ℓ _ => hnorm ℓ
              _ = (B : ℝ) * J := by simp [B, Finset.sum_const, nsmul_eq_mul]
          have hlog : Real.log (Z_beta H0 β / Z_beta (H.bipartOp L) β) ≤ β * (B : ℝ) * J := by
            calc _ ≤ β * opNorm V := hb.trans hb2
              _ ≤ β * ((B : ℝ) * J) := mul_le_mul_of_nonneg_left hV_norm hβ
              _ = β * (B : ℝ) * J := by ring
          have hdiv_pos : 0 < Z_beta H0 β / Z_beta (H.bipartOp L) β :=
            div_pos (Z_beta_pos T.hK0 β) (Z_beta_pos (H.bipartOp_isHermitian L) β)
          have := Real.exp_le_exp.mpr hlog
          rwa [Real.exp_log hdiv_pos] at this
        -- Bound `hsNorm (A_beta H β - approx)^2 / Z_β(H) ≤ opNorm (G(t) - P_QU)^2 * (Z_β(H_0) / Z_β(H))`.
        have hG_err : opNorm (boltzmannOp (H.bipartOp L) t * boltzmannOp H0 (-t) - P_QU) ≤ eps_fn β B J j := by
          -- First prove `G(t) = boltzmannOp H t * boltzmannOp H0 (-t)` is approximated by
          -- `P_N(t) = ∑_{M=0}^N ∑_{q=0}^M t^M C_{M,q}` to arbitrary precision `δ > 0` as `N → ∞`,
          -- using the finite-sum MVT on `E_N(s) = P_N(s) * boltzmannOp H0 (-s) * boltzmannOp H s - 1`!
          have hP_approx := boltzmann_cauchy_approx (H.bipartOp L) H0 V
            (H.bipartOp_isHermitian L) T.hK0 T.eq_sum t ht_pos (Q + U)
          -- Now deduce `opNorm (G(t) - P_QU) ≤ eps_fn β B J j` from `P_N(t) - P_QU` tail bound for every `δ > 0`!
          refine le_of_forall_pos_le_add fun δ hδ => ?_
          obtain ⟨N, hQU_le, hN_err⟩ := hP_approx δ hδ
          set P_N := ∑ M ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (M + 1), ((t ^ M : ℝ) : ℂ) • bigradedC W M q
          have hPN_sub : opNorm (P_N - P_QU) ≤ eps_fn β B J j := by
            -- Split `P_N - P_QU` into (A) `M > Q + U`, `q ≤ min M Q`; (B) `q > Q`.
            have hsplit : P_N - P_QU =
                (∑ M ∈ (Finset.range (N + 1)) \ (Finset.range (Q + U + 1)),
                  ∑ q ∈ Finset.range (min M Q + 1), ((t ^ M : ℝ) : ℂ) • bigradedC W M q) +
                (∑ M ∈ Finset.range (N + 1),
                  ∑ q ∈ (Finset.range (M + 1)) \ (Finset.range (min M Q + 1)),
                    ((t ^ M : ℝ) : ℂ) • bigradedC W M q) := by
              have h1 : ∀ M ∈ Finset.range (N + 1),
                  ∑ q ∈ Finset.range (M + 1), ((t ^ M : ℝ) : ℂ) • bigradedC W M q =
                  (∑ q ∈ Finset.range (min M Q + 1), ((t ^ M : ℝ) : ℂ) • bigradedC W M q) +
                  (∑ q ∈ (Finset.range (M + 1)) \ (Finset.range (min M Q + 1)),
                    ((t ^ M : ℝ) : ℂ) • bigradedC W M q) := fun M _ =>
                (Finset.sum_sdiff (Finset.range_mono (by omega : min M Q + 1 ≤ M + 1))).symm.trans (add_comm _ _)
              calc P_N - P_QU
                  = (∑ M ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (min M Q + 1), ((t ^ M : ℝ) : ℂ) • bigradedC W M q) +
                    (∑ M ∈ Finset.range (N + 1), ∑ q ∈ (Finset.range (M + 1)) \ (Finset.range (min M Q + 1)), ((t ^ M : ℝ) : ℂ) • bigradedC W M q) -
                    P_QU := by
                      simp only [P_N]; rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
                _ = _ := by
                      have hs := Finset.sum_sdiff (Finset.range_mono (by omega : Q + U + 1 ≤ N + 1))
                        (f := fun M => ∑ q ∈ Finset.range (min M Q + 1), ((t ^ M : ℝ) : ℂ) • bigradedC W M q)
                      rw [← hs]; dsimp only [P_QU]
                      rw [add_right_comm, add_sub_cancel_right]
            rw [hsplit]
            refine (opNorm_add_le _ _).trans ?_
            -- Part A: `M ≥ Q + U + 1, q ≤ Q` => `M - q ≥ U + 1`!
            have hA : opNorm (∑ M ∈ (Finset.range (N + 1)) \ (Finset.range (Q + U + 1)),
                ∑ q ∈ Finset.range (min M Q + 1), ((t ^ M : ℝ) : ℂ) • bigradedC W M q) ≤
                Real.exp μ * (1 / 2 : ℝ) ^ U := by
              refine (opNorm_sum_le _ _).trans ?_
              calc _ ≤ ∑ M ∈ (Finset.range (N + 1)) \ (Finset.range (Q + U + 1)),
                      ∑ q ∈ Finset.range (Q + 1), (μ ^ q / (q.factorial : ℝ)) * (1 / 2 : ℝ) ^ (M - q) := by
                      refine Finset.sum_le_sum fun M _ => (opNorm_sum_le _ _).trans ?_
                      refine (Finset.sum_le_sum fun q hq => ?_).trans
                        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity)
                      rw [opNorm_real_smul, _root_.abs_of_nonneg (pow_nonneg ht_pos.le M)]
                      exact hC_norm M q (by have := Finset.mem_range.mp hq; omega)
                _ = ∑ q ∈ Finset.range (Q + 1), (μ ^ q / (q.factorial : ℝ)) *
                      ∑ M ∈ (Finset.range (N + 1)) \ (Finset.range (Q + U + 1)), (1 / 2 : ℝ) ^ (M - q) := by
                      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
                _ ≤ ∑ q ∈ Finset.range (Q + 1), (μ ^ q / (q.factorial : ℝ)) * (1 / 2 : ℝ) ^ U := by
                      refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ (by positivity)
                      have hqQ : q ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
                      calc ∑ M ∈ (Finset.range (N + 1)) \ (Finset.range (Q + U + 1)), (1 / 2 : ℝ) ^ (M - q)
                          = ∑ r ∈ ((Finset.range (N + 1)) \ (Finset.range (Q + U + 1))).image (fun M => M - (Q + U + 1)),
                              (1 / 2 : ℝ) ^ (Q + U + 1 - q + r) := by
                              rw [Finset.sum_image]
                              · refine Finset.sum_congr rfl fun M hM => ?_
                                have h1 : Q + U + 1 ≤ M := by
                                  have := (Finset.mem_sdiff.mp hM).2; simp at this; omega
                                congr 1; omega
                              · intro M1 hM1 M2 hM2 he
                                have h1 : Q + U + 1 ≤ M1 := by
                                  have := (Finset.mem_sdiff.mp hM1).2; simp at this; omega
                                have h2 : Q + U + 1 ≤ M2 := by
                                  have := (Finset.mem_sdiff.mp hM2).2; simp at this; omega
                                omega
                        _ ≤ ∑ r ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (U + 1 + r) := by
                              refine (Finset.sum_le_sum fun r _ =>
                                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : U + 1 + r ≤ Q + U + 1 - q + r)).trans ?_
                              exact Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by
                                obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hr
                                have := Finset.mem_range.mp (Finset.mem_sdiff.mp hM).1
                                exact Finset.mem_range.mpr (by omega)) fun _ _ _ => by positivity
                        _ ≤ (1 / 2 : ℝ) ^ U := by
                              have : ∑ r ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (U + 1 + r) =
                                  (1 / 2 : ℝ) ^ (U + 1) * ∑ r ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ r := by
                                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [← pow_add]
                              rw [this]
                              have hg : ∀ K : ℕ, ∑ r ∈ Finset.range K, (1 / 2 : ℝ) ^ r ≤ 2 := fun K => by
                                have hsum : ∀ n : ℕ, ∑ r ∈ Finset.range n, (1 / 2 : ℝ) ^ r = 2 - 2 * (1 / 2 : ℝ) ^ n := fun n => by
                                  induction n with
                                  | zero => norm_num
                                  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
                                linarith [hsum K, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]
                              calc (1 / 2 : ℝ) ^ (U + 1) * ∑ r ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ r
                                  ≤ (1 / 2 : ℝ) ^ (U + 1) * 2 := mul_le_mul_of_nonneg_left (hg _) (by positivity)
                                _ = (1 / 2 : ℝ) ^ U := by rw [pow_succ]; ring
                _ ≤ Real.exp μ * (1 / 2 : ℝ) ^ U := by
                      rw [← Finset.sum_mul]
                      exact mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)
            -- Part B: `q ≥ Q + 1`!
            have hB : opNorm (∑ M ∈ Finset.range (N + 1),
                ∑ q ∈ (Finset.range (M + 1)) \ (Finset.range (min M Q + 1)),
                  ((t ^ M : ℝ) : ℂ) • bigradedC W M q) ≤
                4 * (Real.exp 1 * μ / (Q : ℝ)) ^ Q := by
              refine (opNorm_sum_le _ _).trans ?_
              have hle_sum : ∑ M ∈ Finset.range (N + 1),
                  opNorm (∑ q ∈ (Finset.range (M + 1)) \ (Finset.range (min M Q + 1)),
                    ((t ^ M : ℝ) : ℂ) • bigradedC W M q) ≤
                  ∑ q ∈ (Finset.range (N + 1)) \ (Finset.range (Q + 1)),
                    (μ ^ q / (q.factorial : ℝ)) * 2 := by
                calc _ ≤ ∑ M ∈ Finset.range (N + 1),
                        ∑ q ∈ (Finset.range (M + 1)) \ (Finset.range (min M Q + 1)),
                          (μ ^ q / (q.factorial : ℝ)) * (1 / 2 : ℝ) ^ (M - q) :=
                      Finset.sum_le_sum fun M _ => (opNorm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => by
                        rw [opNorm_real_smul, _root_.abs_of_nonneg (pow_nonneg ht_pos.le M)]
                        exact hC_norm M q (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sdiff.mp hq).1)))
                  _ ≤ ∑ q ∈ (Finset.range (N + 1)) \ (Finset.range (Q + 1)),
                        (μ ^ q / (q.factorial : ℝ)) * 2 := by
                      have hrewrite : ∑ M ∈ Finset.range (N + 1),
                          ∑ q ∈ (Finset.range (M + 1)) \ (Finset.range (min M Q + 1)),
                            (μ ^ q / (q.factorial : ℝ)) * (1 / 2 : ℝ) ^ (M - q) =
                        ∑ M ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
                          if Q + 1 ≤ q ∧ q ≤ M then (μ ^ q / (q.factorial : ℝ)) * (1 / 2 : ℝ) ^ (M - q) else 0 :=
                        Finset.sum_congr rfl fun M hM => by
                          have hMN : M ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
                          rw [← Finset.sum_filter]
                          have hset : (Finset.range (M + 1)) \ (Finset.range (min M Q + 1)) =
                              (Finset.range (N + 1)).filter (fun q => Q + 1 ≤ q ∧ q ≤ M) := by
                            ext q; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter]; omega
                          refine Finset.sum_congr hset fun _ _ => rfl
                      rw [hrewrite, Finset.sum_comm]
                      have hdrop : ∑ q ∈ Finset.range (N + 1), ∑ M ∈ Finset.range (N + 1),
                          (if Q + 1 ≤ q ∧ q ≤ M then (μ ^ q / (q.factorial : ℝ)) * (1 / 2 : ℝ) ^ (M - q) else 0) =
                        ∑ q ∈ (Finset.range (N + 1)) \ (Finset.range (Q + 1)), ∑ M ∈ Finset.range (N + 1),
                          (if Q + 1 ≤ q ∧ q ≤ M then (μ ^ q / (q.factorial : ℝ)) * (1 / 2 : ℝ) ^ (M - q) else 0) :=
                        (Finset.sum_subset Finset.sdiff_subset fun q hq hns =>
                          Finset.sum_eq_zero fun M _ => by
                            have : q < Q + 1 := by
                              by_contra hge; exact hns (Finset.mem_sdiff.mpr ⟨hq, by simp; omega⟩)
                            simp [show ¬(Q + 1 ≤ q) by omega]).symm
                      rw [hdrop]
                      refine Finset.sum_le_sum fun q hq_mem => ?_
                      have hgeom : ∀ K : ℕ, ∑ r ∈ Finset.range K, (1 / 2 : ℝ) ^ r ≤ 2 := fun K => by
                        have hsum : ∀ n : ℕ, ∑ r ∈ Finset.range n, (1 / 2 : ℝ) ^ r = 2 - 2 * (1 / 2 : ℝ) ^ n := fun n => by
                          induction n with
                          | zero => norm_num
                          | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
                        linarith [hsum K, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]
                      calc ∑ M ∈ Finset.range (N + 1),
                            (if Q + 1 ≤ q ∧ q ≤ M then (μ ^ q / (q.factorial : ℝ)) * (1 / 2 : ℝ) ^ (M - q) else 0)
                          = (μ ^ q / (q.factorial : ℝ)) *
                            ∑ M ∈ (Finset.range (N + 1)).filter (fun M => q ≤ M), (1 / 2 : ℝ) ^ (M - q) := by
                              rw [Finset.mul_sum, Finset.sum_filter]
                              refine Finset.sum_congr rfl fun M _ => ?_
                              by_cases h1 : Q + 1 ≤ q
                              · by_cases h2 : q ≤ M <;> simp [h1, h2]
                              · have hq_mem : q ∈ Finset.range (N + 1) \ Finset.range (Q + 1) := by assumption
                                exfalso; apply h1
                                have := (Finset.mem_sdiff.mp hq_mem).2; simp at this; omega
                        _ ≤ (μ ^ q / (q.factorial : ℝ)) * ∑ r ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ r := by
                              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                              rw [← Finset.sum_image (f := fun r => (1 / 2 : ℝ) ^ r)
                                (g := fun M => M - q) (fun M1 h1 M2 h2 he => by
                                  dsimp only at he
                                  have := (Finset.mem_filter.mp h1).2
                                  have := (Finset.mem_filter.mp h2).2; omega)]
                              exact Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by
                                obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hr
                                have := Finset.mem_range.mp (Finset.mem_filter.mp hM).1
                                exact Finset.mem_range.mpr (by omega)) fun _ _ _ => by positivity
                        _ ≤ (μ ^ q / (q.factorial : ℝ)) * 2 :=
                              mul_le_mul_of_nonneg_left (hgeom _) (by positivity)
              refine hle_sum.trans ?_
              -- Stirling lower bound `q! ≥ (q / e)^q` and ratio `μ / (q + 1) ≤ 1/2` for `q ≥ Q`!
              have hQpos : (0 : ℝ) < (Q : ℝ) := by simp only [Q, Q_fn, Q0_fn]; exact_mod_cast (by omega : 0 < max 1 _ + j)
              have hQge : 2 * Real.exp 1 * μ ≤ (Q : ℝ) := by
                have h1' : Nat.ceil (4 * Real.exp 1 * β * (B : ℝ) * J) ≤ Q := by
                  simp only [Q, Q_fn, Q0_fn]; omega
                have h2' : 4 * Real.exp 1 * β * (B : ℝ) * J ≤
                    (Nat.ceil (4 * Real.exp 1 * β * (B : ℝ) * J) : ℝ) := Nat.le_ceil _
                have h3' : (Nat.ceil (4 * Real.exp 1 * β * (B : ℝ) * J) : ℝ) ≤ (Q : ℝ) := by
                  exact_mod_cast h1'
                have hμ_eq : 2 * Real.exp 1 * μ = 4 * Real.exp 1 * β * (B : ℝ) * J := by
                  dsimp only [μ]; ring
                linarith
              have hfac_lb : ∀ q : ℕ, (q : ℝ) ^ q / Real.exp q ≤ (q.factorial : ℝ) := fun q => by
                rw [div_le_iff₀ (Real.exp_pos _)]
                have := Real.pow_div_factorial_le_exp (q : ℝ) (Nat.cast_nonneg q) q
                have hterm : (q : ℝ) ^ q / (q.factorial : ℝ) ≤ Real.exp q := this
                rw [div_le_iff₀ (by positivity)] at hterm; linarith
              have hterm_le : ∀ q : ℕ, Q ≤ q →
                  μ ^ q / (q.factorial : ℝ) ≤ (Real.exp 1 * μ / (Q : ℝ)) ^ Q * (1 / 2 : ℝ) ^ (q - Q) := by
                intro q hQq
                have hQ_pos_n : 0 < Q := by simp only [Q, Q_fn, Q0_fn]; omega
                have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hQ_pos_n hQq)
                have h1 : μ ^ q / (q.factorial : ℝ) ≤ (Real.exp 1 * μ / (q : ℝ)) ^ q := by
                  have := hfac_lb q
                  have hdiv : μ ^ q / (q.factorial : ℝ) ≤ μ ^ q / ((q : ℝ) ^ q / Real.exp q) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) this
                  refine hdiv.trans_eq ?_
                  rw [div_div_eq_mul_div, show (q : ℝ) = (q : ℝ) * 1 by ring, Real.exp_nat_mul, mul_comm (μ ^ q), ← mul_pow, ← div_pow]
                have h2 : (Real.exp 1 * μ / (q : ℝ)) ^ q ≤ (Real.exp 1 * μ / (Q : ℝ)) ^ q :=
                  pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity) hQpos (by exact_mod_cast hQq)) q
                have h3 : Real.exp 1 * μ / (Q : ℝ) ≤ 1 / 2 := by
                  rw [div_le_div_iff₀ hQpos (by norm_num)]; linarith
                have h4 : (Real.exp 1 * μ / (Q : ℝ)) ^ q =
                    (Real.exp 1 * μ / (Q : ℝ)) ^ Q * (Real.exp 1 * μ / (Q : ℝ)) ^ (q - Q) := by
                  rw [← pow_add, Nat.add_sub_cancel' hQq]
                refine (h1.trans h2).trans ?_
                rw [h4]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 _) (by positivity)
              calc ∑ q ∈ (Finset.range (N + 1)) \ (Finset.range (Q + 1)), (μ ^ q / (q.factorial : ℝ)) * 2
                  ≤ ∑ q ∈ (Finset.range (N + 1)) \ (Finset.range (Q + 1)),
                      2 * (Real.exp 1 * μ / (Q : ℝ)) ^ Q * (1 / 2 : ℝ) ^ (q - Q) :=
                    Finset.sum_le_sum fun q hq => by
                      have hQq : Q ≤ q := by have := (Finset.mem_sdiff.mp hq).2; simp at this; omega
                      linarith [hterm_le q hQq]
                _ ≤ 4 * (Real.exp 1 * μ / (Q : ℝ)) ^ Q := by
                    rw [← Finset.mul_sum]
                    have hg : ∑ q ∈ (Finset.range (N + 1)) \ (Finset.range (Q + 1)), (1 / 2 : ℝ) ^ (q - Q) ≤ 2 := by
                      have hsum : ∀ K : ℕ, ∑ r ∈ Finset.range K, (1 / 2 : ℝ) ^ r ≤ 2 := fun K => by
                        have hs : ∀ n : ℕ, ∑ r ∈ Finset.range n, (1 / 2 : ℝ) ^ r = 2 - 2 * (1 / 2 : ℝ) ^ n := fun n => by
                          induction n with
                          | zero => norm_num
                          | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
                        linarith [hs K, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]
                      calc ∑ q ∈ (Finset.range (N + 1)) \ (Finset.range (Q + 1)), (1 / 2 : ℝ) ^ (q - Q)
                          = ∑ r ∈ ((Finset.range (N + 1)) \ (Finset.range (Q + 1))).image (fun q => q - Q),
                              (1 / 2 : ℝ) ^ r := by
                              rw [Finset.sum_image]
                              intro q1 hq1 q2 hq2 he
                              have h1 : Q + 1 ≤ q1 := by have := (Finset.mem_sdiff.mp hq1).2; simp at this; omega
                              have h2 : Q + 1 ≤ q2 := by have := (Finset.mem_sdiff.mp hq2).2; simp at this; omega
                              omega
                        _ ≤ ∑ r ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ r :=
                              Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by
                                obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
                                have := Finset.mem_range.mp (Finset.mem_sdiff.mp hq).1
                                exact Finset.mem_range.mpr (by omega)) fun _ _ _ => by positivity
                        _ ≤ 2 := hsum (N + 1)
                    nlinarith [show 0 ≤ (Real.exp 1 * μ / (Q : ℝ)) ^ Q by positivity]
            simp only [eps_fn]; linarith
          calc opNorm (boltzmannOp (H.bipartOp L) t * boltzmannOp H0 (-t) - P_QU)
              = opNorm ((boltzmannOp (H.bipartOp L) t * boltzmannOp H0 (-t) - P_N) + (P_N - P_QU)) := by
                  rw [(sub_add_sub_cancel _ _ _).symm]
            _ ≤ opNorm (boltzmannOp (H.bipartOp L) t * boltzmannOp H0 (-t) - P_N) + opNorm (P_N - P_QU) :=
                  opNorm_add_le _ _
            _ ≤ δ + eps_fn β B J j := add_le_add hN_err hPN_sub
            _ = eps_fn β B J j + δ := add_comm _ _
        have hhs_err : hsNorm (A_beta (H.bipartOp L) β - approx) ^ 2 / Z_beta (H.bipartOp L) β ≤
            (eps_fn β B J j) ^ 2 * Real.exp (β * (B : ℝ) * J) := by
          have hA_eq : A_beta (H.bipartOp L) β - approx =
              (boltzmannOp (H.bipartOp L) t * boltzmannOp H0 (-t) - P_QU) *
                (boltzmannOp T.KL t ⊗ₖ boltzmannOp T.KR t) := by
            rw [sub_mul, ← boltzmannOp_kronecker_sum,
              show (T.KL ⊗ₖ (1 : Matrix _ _ ℂ) + (1 : Matrix _ _ ℂ) ⊗ₖ T.KR) = H0 from rfl,
              Matrix.mul_assoc, ← boltzmannOp_add, neg_add_cancel, boltzmannOp_zero, Matrix.mul_one]
            congr 1
            rw [show H0 = T.KL ⊗ₖ (1 : Matrix _ _ ℂ) + (1 : Matrix _ _ ℂ) ⊗ₖ T.KR from rfl,
              boltzmannOp_kronecker_sum]
          rw [hA_eq]
          have h1 := hsNorm_mul_le_opNorm_hsNorm
            (boltzmannOp (H.bipartOp L) t * boltzmannOp H0 (-t) - P_QU)
            (boltzmannOp T.KL t ⊗ₖ boltzmannOp T.KR t)
          have hA0_sq : hsNorm (boltzmannOp T.KL t ⊗ₖ boltzmannOp T.KR t) ^ 2 = Z_beta H0 β := by
            rw [hsNorm_kronecker, mul_pow, hsNorm_boltzmannOp_half_sq T.hKL,
              hsNorm_boltzmannOp_half_sq T.hKR, show 2 * t = β by simp [t]; ring,
              (Z_beta_kronecker_sum T.hKL T.hKR β).symm]; rfl
          have hsq : hsNorm ((boltzmannOp (H.bipartOp L) t * boltzmannOp H0 (-t) - P_QU) *
              (boltzmannOp T.KL t ⊗ₖ boltzmannOp T.KR t)) ^ 2 ≤
              (eps_fn β B J j) ^ 2 * Z_beta H0 β := by
            rw [← hA0_sq, ← mul_pow]
            have hle := h1.trans (mul_le_mul_of_nonneg_right hG_err (hsNorm_nonneg _))
            exact pow_le_pow_left₀ (hsNorm_nonneg _) hle 2
          calc _ ≤ ((eps_fn β B J j) ^ 2 * Z_beta H0 β) / Z_beta (H.bipartOp L) β :=
                div_le_div_of_nonneg_right hsq (Z_beta_pos (H.bipartOp_isHermitian L) β).le
            _ = (eps_fn β B J j) ^ 2 * (Z_beta H0 β / Z_beta (H.bipartOp L) β) := by ring
            _ ≤ (eps_fn β B J j) ^ 2 * Real.exp (β * (B : ℝ) * J) :=
                mul_le_mul_of_nonneg_left hZ_ratio (sq_nonneg _)
        exact ⟨S_top, hS_card.trans hDa_q, hS_tail.trans hhs_err⟩
      -- 3. Shell Hölder inequality + convergence of `∑' j, a_fn β B d k J j`.
      choose S_top hS_card hS_tail using htail_bound
      have hsummable : Summable (a_fn β B d k J) := by
        -- Clean comparison against `(1 / 2) ^ j` using `Nat.choose (U + 2Q) (2Q) ≤ (e * (1 + U / (2Q)))^{2Q}`!
        -- For large `j`:
        --   `M_{j+1} ≤ K_M ^ (j + 1) * (log (j + 3)) ^ (2 * (j + 1))`
        --   `eps_j   ≤ K_e * (j + 2) ^ (-j)`
        -- so `a_j ≤ (1 / 2)^j` since `(log(j+3))^{2(1-α)} / (j+2)^{2α} → 0`!
        have ha_nn : ∀ j, 0 ≤ a_fn β B d k J j := fun j =>
          mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (Real.rpow_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) _)
        set Q0 := Q0_fn β B J
        set R0 := max 1 (B * d ^ (2 * (k / 2)))
        have hch_bd : ∀ a b : ℕ, 1 ≤ b →
            (Nat.choose (a + b) b : ℝ) ≤ (Real.exp 1 * (1 + (a : ℝ) / (b : ℝ))) ^ b := fun a b hb => by
          have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
          have h1 : (Nat.choose (a + b) b : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ b / (b.factorial : ℝ) := by
            have hd := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left b a)
            rw [Nat.add_sub_cancel] at hd
            have hfac : (Nat.choose (a + b) b : ℝ) * (b.factorial : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ b := by
              have hnat : Nat.choose (a + b) b * b.factorial ≤ (a + b) ^ b := by
                have := Nat.descFactorial_eq_factorial_mul_choose (a + b) b
                rw [mul_comm] at this; rw [← this]; exact Nat.descFactorial_le_pow (a + b) b
              exact_mod_cast hnat
            exact (le_div_iff₀ (by positivity)).mpr hfac
          have h2 : (b : ℝ) ^ b / Real.exp b ≤ (b.factorial : ℝ) := by
            rw [div_le_iff₀ (Real.exp_pos _)]
            have ht := Real.pow_div_factorial_le_exp (b : ℝ) (Nat.cast_nonneg b) b
            rw [div_le_iff₀ (by positivity)] at ht; linarith
          refine (h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h2)).trans_eq ?_
          rw [div_div_eq_mul_div, show (b : ℝ) = (b : ℝ) * 1 by ring, Real.exp_nat_mul,
            mul_comm (((a + b : ℕ) : ℝ) ^ b),
            ← mul_pow, ← div_pow]
          congr 1; push_cast; field_simp [hb_pos.ne']; ring
        let C_M : ℝ := max (16 * (R0 : ℝ) * (Real.exp 1 * (3 + (Q0 : ℝ))) ^ 2 * ((Q0 : ℝ) + 2 + 2 / α) ^ 2) 1
        have hCM_ge1 : 1 ≤ C_M := le_max_right _ _
        have hCM_pos : 0 < C_M := lt_of_lt_of_le zero_lt_one hCM_ge1
        have hM_le : ∀ j : ℕ,
            (M_fn β B d k J (j + 1) : ℝ) ≤
              (C_M * (1 + (2 / α) * Real.log ((j + 3 : ℕ) : ℝ)) ^ 3) ^ (Q0 + j + 1) := by
          intro j
          set Q := Q0 + (j + 1)
          set U := U_fn β B J (j + 1)
          set Lval : ℝ := 1 + (2 / α) * Real.log ((j + 3 : ℕ) : ℝ)
          have hQ1 : 1 ≤ Q := by simp only [Q, Q0, Q0_fn]; omega
          have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
          have hQ1r : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
          have hlog_nn : 0 ≤ Real.log ((j + 3 : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j + 3))
          have h2a_pos : (0 : ℝ) < 2 / α := div_pos (by norm_num) hα0
          have hLval_eq : Lval = 1 + (2 / α) * Real.log ((j + 3 : ℕ) : ℝ) := rfl
          have hL1 : 1 ≤ Lval := by
            rw [hLval_eq]; linarith [mul_nonneg h2a_pos.le hlog_nn]
          have hL0 : 0 ≤ Lval := by linarith
          have hQ0_nn : (0 : ℝ) ≤ (Q0 : ℝ) := Nat.cast_nonneg Q0
          have hU_le : (U : ℝ) ≤ (Q0 : ℝ) + (2 / α) * ((j + 2 : ℕ) : ℝ) * Real.log ((j + 3 : ℕ) : ℝ) + 1 := by
            have hcl := Nat.ceil_lt_add_one
              (mul_nonneg (mul_nonneg h2a_pos.le (Nat.cast_nonneg (j + 2))) hlog_nn)
            have hU_eq : (U : ℝ) = (Q0 : ℝ) +
                ((Nat.ceil ((2 / α) * ((j + 2 : ℕ) : ℝ) * Real.log ((j + 3 : ℕ) : ℝ)) : ℕ) : ℝ) := by
              dsimp only [U, U_fn, Q0]
              rw [show j + 1 + 1 = j + 2 by omega, show j + 1 + 2 = j + 3 by omega, Nat.cast_add]
            linarith
          have hj2_le : ((j + 2 : ℕ) : ℝ) ≤ 2 * (Q : ℝ) := by
            have hQ0_1 : 1 ≤ Q0 := le_max_left 1 _
            have : j + 2 ≤ 2 * Q := by simp only [Q]; omega
            exact_mod_cast this
          have hU_over_2Q : (U : ℝ) / (2 * (Q : ℝ)) ≤
              (Q0 : ℝ) / 2 + 1 + (2 / α) * Real.log ((j + 3 : ℕ) : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have hterm : (2 / α) * ((j + 2 : ℕ) : ℝ) * Real.log ((j + 3 : ℕ) : ℝ) ≤
                2 * (Q : ℝ) * ((2 / α) * Real.log ((j + 3 : ℕ) : ℝ)) := by
              nlinarith [mul_nonneg h2a_pos.le hlog_nn]
            have hconst : (Q0 : ℝ) + 1 ≤ ((Q0 : ℝ) / 2 + 1) * (2 * (Q : ℝ)) := by nlinarith
            linarith
          have hch := hch_bd (U + Q) (2 * Q) (by omega)
          have hch_rw : Nat.choose (U + 3 * Q) (2 * Q) = Nat.choose ((U + Q) + 2 * Q) (2 * Q) := by
            congr 1; omega
          rw [← hch_rw] at hch
          have hpow2 : 1 + ((U + Q : ℕ) : ℝ) / ((2 * Q : ℕ) : ℝ) ≤ (3 + (Q0 : ℝ)) * Lval := by
            have h2q : ((2 * Q : ℕ) : ℝ) = 2 * (Q : ℝ) := by push_cast; rfl
            have hdiv_eq : ((U + Q : ℕ) : ℝ) / (2 * (Q : ℝ)) = (U : ℝ) / (2 * (Q : ℝ)) + 1 / 2 := by
              push_cast; field_simp [hQ_pos.ne']; ring
            rw [h2q, hdiv_eq, hLval_eq]
            have hstep : 1 + ((Q0 : ℝ) / 2 + 1 + (2 / α) * Real.log ((j + 3 : ℕ) : ℝ)) + 1 / 2 ≤
                (3 + (Q0 : ℝ)) * (1 + (2 / α) * Real.log ((j + 3 : ℕ) : ℝ)) := by
              nlinarith [mul_nonneg h2a_pos.le hlog_nn]
            linarith
          have h1 : (M_fn β B d k J (j + 1) : ℝ) ≤
              2 * ((Q + U + 1 : ℕ) : ℝ) * ((Q + 1 : ℕ) : ℝ) * (R0 : ℝ) ^ Q *
                (Real.exp 1 * (3 + (Q0 : ℝ)) * Lval) ^ (2 * Q) := by
            have hM1 : (1 : ℝ) ≤ ((Q + U + 1 : ℕ) : ℝ) * ((Q + 1 : ℕ) : ℝ) * (R0 : ℝ) ^ Q *
                (Nat.choose (U + 3 * Q) (2 * Q) : ℝ) := by
              have hch1 : 1 ≤ Nat.choose (U + 3 * Q) (2 * Q) := Nat.choose_pos (by omega)
              have hR1 : 1 ≤ R0 := le_max_left _ _
              exact_mod_cast (by
                calc 1 = 1 * 1 * 1 * 1 := by ring
                  _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
                      (Nat.one_le_pow _ _ hR1)) hch1)
            have hraw : (M_fn β B d k J (j + 1) : ℝ) ≤
                2 * (((Q + U + 1 : ℕ) : ℝ) * ((Q + 1 : ℕ) : ℝ) * (R0 : ℝ) ^ Q *
                  (Nat.choose (U + 3 * Q) (2 * Q) : ℝ)) := by
              have hMeq : (M_fn β B d k J (j + 1) : ℝ) =
                  1 + ((Q + U + 1 : ℕ) : ℝ) * ((Q + 1 : ℕ) : ℝ) * (R0 : ℝ) ^ Q *
                    (Nat.choose (U + 3 * Q) (2 * Q) : ℝ) := by
                simp only [M_fn, Q, U, Q0, R0, Q_fn]; push_cast; rfl
              linarith
            have hch2 : (Nat.choose (U + 3 * Q) (2 * Q) : ℝ) ≤
                (Real.exp 1 * (3 + (Q0 : ℝ)) * Lval) ^ (2 * Q) := by
              refine hch.trans (pow_le_pow_left₀ (by positivity) ?_ (2 * Q))
              calc Real.exp 1 * (1 + ((U + Q : ℕ) : ℝ) / ((2 * Q : ℕ) : ℝ))
                  ≤ Real.exp 1 * ((3 + (Q0 : ℝ)) * Lval) :=
                    mul_le_mul_of_nonneg_left hpow2 (Real.exp_pos 1).le
                _ = Real.exp 1 * (3 + (Q0 : ℝ)) * Lval := by ring
            have hcoeff_nn : 0 ≤ 2 * ((Q + U + 1 : ℕ) : ℝ) * ((Q + 1 : ℕ) : ℝ) * (R0 : ℝ) ^ Q := by
              positivity
            have hmul := mul_le_mul_of_nonneg_left hch2 hcoeff_nn
            linarith
          have h2 : ((Q + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Q := by
            have hnat : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n => by
              induction n with
              | zero => simp
              | succ n ih => rw [pow_succ]; omega
            exact_mod_cast hnat Q
          have h3 : ((Q + U + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Q * ((Q0 : ℝ) + 2 + 2 / α) * Lval := by
            have hQ_le : (Q : ℝ) ≤ (2 : ℝ) ^ Q := by
              have : (Q : ℝ) + 1 = ((Q + 1 : ℕ) : ℝ) := by push_cast; rfl
              linarith
            have hterm : (2 / α) * ((j + 2 : ℕ) : ℝ) * Real.log ((j + 3 : ℕ) : ℝ) ≤
                2 * (Q : ℝ) * ((2 / α) * Real.log ((j + 3 : ℕ) : ℝ)) := by
              nlinarith [mul_nonneg h2a_pos.le hlog_nn]
            have hsum_q : ((Q + U + 1 : ℕ) : ℝ) ≤ (Q : ℝ) * (2 * Lval) + ((Q0 : ℝ) + 2) := by
              have hcast : ((Q + U + 1 : ℕ) : ℝ) = (Q : ℝ) + (U : ℝ) + 1 := by push_cast; rfl
              rw [hcast, hLval_eq]; linarith
            have h2Q2 : (2 : ℝ) ≤ (2 : ℝ) ^ Q := by
              calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
                _ ≤ (2 : ℝ) ^ Q := pow_le_pow_right₀ (by norm_num) hQ1
            have hpart1 : (Q : ℝ) * (2 * Lval) ≤ (2 : ℝ) ^ Q * 2 * Lval := by
              calc (Q : ℝ) * (2 * Lval) = 2 * ((Q : ℝ) * Lval) := by ring
                _ ≤ 2 * ((2 : ℝ) ^ Q * Lval) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ_le hL0) (by norm_num)
                _ = (2 : ℝ) ^ Q * 2 * Lval := by ring
            have hpart2 : (Q0 : ℝ) + 2 ≤ (2 : ℝ) ^ Q * ((Q0 : ℝ) + 2 / α) * Lval := by
              have h2a_gt4 : (4 : ℝ) < 2 / α := (lt_div_iff₀ hα0).mpr (by linarith)
              have hA1 : (Q0 : ℝ) + 2 ≤ (Q0 : ℝ) + 2 / α := by linarith
              have hA2 : (Q0 : ℝ) + 2 / α ≤ ((Q0 : ℝ) + 2 / α) * Lval := le_mul_of_one_le_right (by linarith) hL1
              have hA3 : ((Q0 : ℝ) + 2 / α) * Lval ≤ (2 : ℝ) ^ Q * (((Q0 : ℝ) + 2 / α) * Lval) :=
                le_mul_of_one_le_left (by nlinarith) (by linarith)
              linarith
            have hdist : (2 : ℝ) ^ Q * ((Q0 : ℝ) + 2 + 2 / α) * Lval =
                (2 : ℝ) ^ Q * 2 * Lval + (2 : ℝ) ^ Q * ((Q0 : ℝ) + 2 / α) * Lval := by ring
            have hfull : (Q : ℝ) * (2 * Lval) + ((Q0 : ℝ) + 2) ≤ (2 : ℝ) ^ Q * ((Q0 : ℝ) + 2 + 2 / α) * Lval := by
              rw [hdist]; exact add_le_add hpart1 hpart2
            exact hsum_q.trans hfull
          have h2q_exp : (Real.exp 1 * (3 + (Q0 : ℝ)) * Lval) ^ (2 * Q) =
              ((Real.exp 1 * (3 + (Q0 : ℝ))) ^ 2 * Lval ^ 2) ^ Q := by
            rw [pow_mul, mul_pow]
          refine h1.trans ?_; rw [h2q_exp]
          have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ Q := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
              _ ≤ (2 : ℝ) ^ Q := pow_le_pow_right₀ (by norm_num) hQ1
          have hK1 : 1 ≤ (Q0 : ℝ) + 2 + 2 / α := by linarith
          have hK_le : (Q0 : ℝ) + 2 + 2 / α ≤ ((Q0 : ℝ) + 2 + 2 / α) ^ Q :=
            le_self_pow₀ hK1 (by omega)
          have h8 : (2 : ℝ) ^ Q * (2 : ℝ) ^ Q * (2 : ℝ) ^ Q = (8 : ℝ) ^ Q := by
            rw [← mul_pow, ← mul_pow]; norm_num
          have hstep1 : 2 * ((Q + U + 1 : ℕ) : ℝ) * ((Q + 1 : ℕ) : ℝ) ≤
              (8 * ((Q0 : ℝ) + 2 + 2 / α)) ^ Q * Lval := by
            calc 2 * ((Q + U + 1 : ℕ) : ℝ) * ((Q + 1 : ℕ) : ℝ)
                ≤ (2 : ℝ) ^ Q * ((2 : ℝ) ^ Q * ((Q0 : ℝ) + 2 + 2 / α) * Lval) * (2 : ℝ) ^ Q := by
                    have hA : 2 * ((Q + U + 1 : ℕ) : ℝ) ≤
                        (2 : ℝ) ^ Q * ((2 : ℝ) ^ Q * ((Q0 : ℝ) + 2 + 2 / α) * Lval) :=
                      mul_le_mul h2_le h3 (Nat.cast_nonneg _) (by positivity)
                    exact mul_le_mul hA h2 (Nat.cast_nonneg _) (by positivity)
              _ = (8 : ℝ) ^ Q * ((Q0 : ℝ) + 2 + 2 / α) * Lval := by rw [← h8]; ring
              _ ≤ (8 : ℝ) ^ Q * ((Q0 : ℝ) + 2 + 2 / α) ^ Q * Lval :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hK_le (by positivity)) hL0
              _ = (8 * ((Q0 : ℝ) + 2 + 2 / α)) ^ Q * Lval := by rw [← mul_pow]
          have hL_abs : Lval ≤ Lval ^ Q := le_self_pow₀ hL1 (by omega)
          have hbase : 8 * ((Q0 : ℝ) + 2 + 2 / α) * (R0 : ℝ) * (Real.exp 1 * (3 + (Q0 : ℝ))) ^ 2 ≤ C_M := by
            have hX : 8 * ((Q0 : ℝ) + 2 + 2 / α) ≤ 16 * ((Q0 : ℝ) + 2 + 2 / α) ^ 2 := by
              have hsq : (Q0 : ℝ) + 2 + 2 / α ≤ ((Q0 : ℝ) + 2 + 2 / α) ^ 2 := by
                rw [sq]; exact le_mul_of_one_le_right (by linarith) hK1
              linarith
            have h1' : 8 * ((Q0 : ℝ) + 2 + 2 / α) * ((R0 : ℝ) * (Real.exp 1 * (3 + (Q0 : ℝ))) ^ 2) ≤
                16 * ((Q0 : ℝ) + 2 + 2 / α) ^ 2 * ((R0 : ℝ) * (Real.exp 1 * (3 + (Q0 : ℝ))) ^ 2) :=
              mul_le_mul_of_nonneg_right hX (by positivity)
            refine (le_trans (by linarith) h1').trans (le_trans (le_of_eq (by ring)) (le_max_left _ _))
          have hQeq : Q = Q0 + j + 1 := by simp only [Q]; omega
          rw [← hQeq]
          calc 2 * ((Q + U + 1 : ℕ) : ℝ) * ((Q + 1 : ℕ) : ℝ) * (R0 : ℝ) ^ Q *
                ((Real.exp 1 * (3 + (Q0 : ℝ))) ^ 2 * Lval ^ 2) ^ Q
              ≤ ((8 * ((Q0 : ℝ) + 2 + 2 / α)) ^ Q * Lval) * (R0 : ℝ) ^ Q *
                ((Real.exp 1 * (3 + (Q0 : ℝ))) ^ 2 * Lval ^ 2) ^ Q :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep1 (by positivity)) (by positivity)
            _ ≤ ((8 * ((Q0 : ℝ) + 2 + 2 / α)) ^ Q * Lval ^ Q) * (R0 : ℝ) ^ Q *
                ((Real.exp 1 * (3 + (Q0 : ℝ))) ^ 2 * Lval ^ 2) ^ Q := by
                have := mul_le_mul_of_nonneg_left hL_abs (by positivity : 0 ≤ (8 * ((Q0 : ℝ) + 2 + 2 / α)) ^ Q)
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) (by positivity)
            _ = (8 * ((Q0 : ℝ) + 2 + 2 / α) * (R0 : ℝ) * (Real.exp 1 * (3 + (Q0 : ℝ))) ^ 2 * Lval ^ 3) ^ Q := by
                simp only [← mul_pow]; congr 1; ring
            _ ≤ (C_M * Lval ^ 3) ^ Q := pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_right hbase (by positivity)) Q
        -- Compare `a_fn j` directly against `K_0 * (1 / 2)^j` for `j ≥ j_start`!
        have heps_le : ∀ j : ℕ, 1 ≤ j →
            eps_fn β B J j ≤ (4 + Real.exp μ) * ((Real.exp 1 * μ + 1) / ((j + 1 : ℕ) : ℝ)) ^ j := fun j hj => by
          set Q := Q_fn β B J j
          set U := U_fn β B J j
          have hQge_j1 : j + 1 ≤ Q := by simp only [Q, Q_fn, Q0_fn]; omega
          have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
          have hQge_mu : 2 * Real.exp 1 * μ ≤ (Q : ℝ) := by
            have h1' : Nat.ceil (4 * Real.exp 1 * β * (B : ℝ) * J) ≤ Q := by
              simp only [Q, Q_fn, Q0_fn]; omega
            have h2' : 4 * Real.exp 1 * β * (B : ℝ) * J ≤
                (Nat.ceil (4 * Real.exp 1 * β * (B : ℝ) * J) : ℝ) := Nat.le_ceil _
            have h3' : (Nat.ceil (4 * Real.exp 1 * β * (B : ℝ) * J) : ℝ) ≤ (Q : ℝ) := by
              exact_mod_cast h1'
            have hμ_eq : 2 * Real.exp 1 * μ = 4 * Real.exp 1 * β * (B : ℝ) * J := by
              dsimp only [μ]; ring
            linarith
          have h1 : (Real.exp 1 * μ / (Q : ℝ)) ^ Q ≤ ((Real.exp 1 * μ + 1) / ((j + 1 : ℕ) : ℝ)) ^ j := by
            have hμ_nn : 0 ≤ μ := by
              dsimp only [μ]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hβ) (Nat.cast_nonneg B)) hJ.le
            have heμ_nn : 0 ≤ Real.exp 1 * μ := mul_nonneg (Real.exp_pos 1).le hμ_nn
            have hq_nn : 0 ≤ Real.exp 1 * μ / (Q : ℝ) := div_nonneg heμ_nn hQpos.le
            have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
            have hle1 : Real.exp 1 * μ / (Q : ℝ) ≤ 1 := by
              rw [div_le_one hQpos]; linarith
            refine (pow_le_pow_of_le_one hq_nn hle1 (by omega : j ≤ Q)).trans ?_
            exact pow_le_pow_left₀ hq_nn (by
              calc Real.exp 1 * μ / (Q : ℝ)
                  ≤ Real.exp 1 * μ / ((j + 1 : ℕ) : ℝ) :=
                    div_le_div_of_nonneg_left heμ_nn hj1_pos (by exact_mod_cast hQge_j1)
                _ ≤ (Real.exp 1 * μ + 1) / ((j + 1 : ℕ) : ℝ) :=
                    div_le_div_of_nonneg_right (by linarith) hj1_pos.le) j
          have h2 : (1 / 2 : ℝ) ^ U ≤ ((Real.exp 1 * μ + 1) / ((j + 1 : ℕ) : ℝ)) ^ j := by
            have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
              have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
              have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
                rw [Real.exp_neg] at h1
                have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
                rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul; linarith
              exact (Real.le_log_iff_exp_le (by norm_num)).mpr h2
            have hU_lb : (1 / α) * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ) ≤ (U : ℝ) * Real.log 2 := by
              have hcl : (2 / α) * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ) ≤ (U : ℝ) := by
                simp only [U, U_fn]; exact_mod_cast (Nat.le_ceil _ |>.trans (Nat.cast_le (α := ℝ).mpr (Nat.le_add_left _ _)))
              have hl_nn : 0 ≤ Real.log ((j + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j + 2))
              have hhalf : (1 / α) * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ) ≤
                  (U : ℝ) * (1 / 2) := by
                have heq : (1 / α) * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ) =
                    ((2 / α) * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) * (1 / 2) := by ring
                linarith
              exact hhalf.trans (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _))
            have hpow_le : (1 / 2 : ℝ) ^ U ≤ ((j + 2 : ℕ) : ℝ) ^ (-(j : ℝ)) := by
              have hj_le_exp : (j : ℝ) ≤ (1 / α) * ((j + 1 : ℕ) : ℝ) := by
                have h1a : (1 : ℝ) ≤ 1 / α := (le_div_iff₀ hα0).mpr (by linarith)
                have hj1 : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
                exact hj1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h1a)
              have hl_nn : 0 ≤ Real.log ((j + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j + 2))
              have hexp_le : (j : ℝ) * Real.log ((j + 2 : ℕ) : ℝ) ≤ (U : ℝ) * Real.log 2 :=
                (mul_le_mul_of_nonneg_right hj_le_exp hl_nn).trans hU_lb
              have hj2_pos : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
              rw [Real.rpow_def_of_pos hj2_pos]
              rw [show (1 / 2 : ℝ) ^ U = Real.exp (-(U : ℝ) * Real.log 2) by
                rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), ← inv_pow, one_div]]
              exact Real.exp_le_exp.mpr (by linarith)
            have hμ_nn : 0 ≤ μ := by
              dsimp only [μ]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hβ) (Nat.cast_nonneg B)) hJ.le
            have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
            have hj2_nn : (0 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
            refine hpow_le.trans ?_
            rw [Real.rpow_neg hj2_nn, Real.rpow_natCast, ← inv_pow]
            exact pow_le_pow_left₀ (inv_nonneg.mpr hj2_nn) (by
              calc (((j + 2 : ℕ) : ℝ))⁻¹ = 1 / ((j + 2 : ℕ) : ℝ) := (one_div _).symm
                _ ≤ 1 / ((j + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_left zero_le_one hj1_pos (by exact_mod_cast (by omega : j + 1 ≤ j + 2))
                _ ≤ (Real.exp 1 * μ + 1) / ((j + 1 : ℕ) : ℝ) :=
                    div_le_div_of_nonneg_right (by linarith [mul_nonneg (Real.exp_pos 1).le hμ_nn]) hj1_pos.le) j
          simp only [eps_fn]
          have hsum_e := add_le_add
            (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4))
            (mul_le_mul_of_nonneg_left h2 (Real.exp_pos μ).le)
          linarith
        -- Since `α > 0`, `log(j+3)^{3(1-α)} / (j+1)^{2α} → 0`, so `a_fn (j + j0) ≤ K0 * (1/2)^j`!
        let C_L : ℝ := 1 + (2 / α) * (6 / α)
        let C_base : ℝ := C_M ^ (1 - α) * C_L ^ (3 * (1 - α)) * (Real.exp 1 * μ + 1) ^ (2 * α) * (3 : ℝ) ^ α
        let K_0 : ℝ := (C_M ^ (1 - α) * C_L ^ (3 * (1 - α))) ^ (Q0 + 1) *
          ((4 + Real.exp μ) ^ 2 * Real.exp (β * (B : ℝ) * J)) ^ α
        have hCL_pos : 0 < C_L := by
          dsimp only [C_L]; exact add_pos zero_lt_one (mul_pos (div_pos (by norm_num) hα0) (div_pos (by norm_num) hα0))
        have hCM_rpow_pos : 0 < C_M ^ (1 - α) := Real.rpow_pos_of_pos hCM_pos (1 - α)
        have hCL_rpow_pos : 0 < C_L ^ (3 * (1 - α)) := Real.rpow_pos_of_pos hCL_pos (3 * (1 - α))
        have hμ_nn0 : 0 ≤ μ := by
          dsimp only [μ]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hβ) (Nat.cast_nonneg B)) hJ.le
        have hCbase_pos : 0 < C_base := by
          dsimp only [C_base]
          have h3 := Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_pos 1).le hμ_nn0) zero_lt_one) (2 * α)
          have h4 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) α
          exact mul_pos (mul_pos (mul_pos hCM_rpow_pos hCL_rpow_pos) h3) h4
        have hK0_pos : 0 < K_0 := by
          dsimp only [K_0]
          have h3 := Real.rpow_pos_of_pos (mul_pos (pow_pos (add_pos (by norm_num : (0 : ℝ) < 4) (Real.exp_pos μ)) 2) (Real.exp_pos (β * (B : ℝ) * J))) α
          exact mul_pos (pow_pos (mul_pos hCM_rpow_pos hCL_rpow_pos) _) h3
        have hbase_le : ∀ j : ℕ, 1 ≤ j →
            a_fn β B d k J j ≤ K_0 * ((j + 3 : ℕ) : ℝ) ^ ((Q0 + 1 : ℝ) * (α / 2)) *
              (C_base / ((j + 1 : ℕ) : ℝ) ^ α) ^ j := by
          intro j hj
          have hj3_pos : (0 : ℝ) < ((j + 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hlog_rpow : Real.log ((j + 3 : ℕ) : ℝ) ≤ (6 / α) * ((j + 3 : ℕ) : ℝ) ^ (α / 6) := by
            have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hj3_pos (α / 6))
            rw [Real.log_rpow hj3_pos] at hsub
            have h1 : (α / 6) * Real.log ((j + 3 : ℕ) : ℝ) ≤ ((j + 3 : ℕ) : ℝ) ^ (α / 6) := by linarith
            calc Real.log ((j + 3 : ℕ) : ℝ)
                = (6 / α) * ((α / 6) * Real.log ((j + 3 : ℕ) : ℝ)) := by field_simp [hα0.ne']; ring
              _ ≤ (6 / α) * ((j + 3 : ℕ) : ℝ) ^ (α / 6) := mul_le_mul_of_nonneg_left h1 (by positivity)
          have hL_bd : 1 + (2 / α) * Real.log ((j + 3 : ℕ) : ℝ) ≤ C_L * ((j + 3 : ℕ) : ℝ) ^ (α / 6) := by
            have h1_le : (1 : ℝ) ≤ ((j + 3 : ℕ) : ℝ) ^ (α / 6) :=
              Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ j + 3)) (by positivity)
            calc 1 + (2 / α) * Real.log ((j + 3 : ℕ) : ℝ)
                ≤ 1 * ((j + 3 : ℕ) : ℝ) ^ (α / 6) + (2 / α) * ((6 / α) * ((j + 3 : ℕ) : ℝ) ^ (α / 6)) :=
                  add_le_add (by simpa using h1_le) (mul_le_mul_of_nonneg_left hlog_rpow (by positivity))
              _ = C_L * ((j + 3 : ℕ) : ℝ) ^ (α / 6) := by dsimp only [C_L]; ring
          have hM_bd : (M_fn β B d k J (j + 1) : ℝ) ^ (1 - α) ≤
              (C_M ^ (1 - α) * C_L ^ (3 * (1 - α))) ^ (Q0 + 1) *
                ((j + 3 : ℕ) : ℝ) ^ ((Q0 + 1 : ℝ) * (α / 2)) *
                (C_M ^ (1 - α) * C_L ^ (3 * (1 - α)) * ((j + 3 : ℕ) : ℝ) ^ (α / 2)) ^ j := by
            have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) (hM_le j) (by linarith : 0 ≤ 1 - α)
            refine h1.trans ?_
            have hL_nn : 0 ≤ 1 + (2 / α) * Real.log ((j + 3 : ℕ) : ℝ) := by
              have hl := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j + 3) : (1 : ℝ) ≤ ((j + 3 : ℕ) : ℝ))
              positivity
            have hL3 : (1 + (2 / α) * Real.log ((j + 3 : ℕ) : ℝ)) ^ 3 ≤
                C_L ^ 3 * ((j + 3 : ℕ) : ℝ) ^ (α / 2) := by
              refine (pow_le_pow_left₀ hL_nn hL_bd 3).trans_eq ?_
              rw [mul_pow, ← Real.rpow_natCast (((j + 3 : ℕ) : ℝ) ^ (α / 6)) 3, ← Real.rpow_mul hj3_pos.le]
              congr 2; ring
            have hbase_m : C_M * (1 + (2 / α) * Real.log ((j + 3 : ℕ) : ℝ)) ^ 3 ≤
                C_M * C_L ^ 3 * ((j + 3 : ℕ) : ℝ) ^ (α / 2) := by
              have := mul_le_mul_of_nonneg_left hL3 hCM_pos.le; linarith
            have hrpow2_pos : 0 < ((j + 3 : ℕ) : ℝ) ^ (α / 2) := Real.rpow_pos_of_pos hj3_pos (α / 2)
            have hbase_pos : 0 < C_M * C_L ^ 3 * ((j + 3 : ℕ) : ℝ) ^ (α / 2) := by positivity
            have hLHS_nn : 0 ≤ (C_M * (1 + (2 / α) * Real.log ((j + 3 : ℕ) : ℝ)) ^ 3) ^ (Q0 + j + 1) :=
              pow_nonneg (mul_nonneg hCM_pos.le (pow_nonneg hL_nn 3)) _
            calc ((C_M * (1 + (2 / α) * Real.log ((j + 3 : ℕ) : ℝ)) ^ 3) ^ (Q0 + j + 1)) ^ (1 - α)
                ≤ ((C_M * C_L ^ 3 * ((j + 3 : ℕ) : ℝ) ^ (α / 2)) ^ (Q0 + j + 1)) ^ (1 - α) :=
                  Real.rpow_le_rpow hLHS_nn (pow_le_pow_left₀ (mul_nonneg hCM_pos.le (pow_nonneg hL_nn 3)) hbase_m _) (by linarith)
              _ = ((C_M * C_L ^ 3 * ((j + 3 : ℕ) : ℝ) ^ (α / 2)) ^ (1 - α)) ^ (Q0 + j + 1) := by
                  rw [← Real.rpow_natCast _ (Q0 + j + 1), ← Real.rpow_mul hbase_pos.le,
                    mul_comm ((Q0 + j + 1 : ℕ) : ℝ) (1 - α), Real.rpow_mul hbase_pos.le, Real.rpow_natCast]
              _ ≤ (C_M ^ (1 - α) * C_L ^ (3 * (1 - α)) * ((j + 3 : ℕ) : ℝ) ^ (α / 2)) ^ (Q0 + j + 1) := by
                  refine pow_le_pow_left₀ (Real.rpow_nonneg hbase_pos.le _) ?_ _
                  rw [Real.mul_rpow (mul_nonneg hCM_pos.le (pow_nonneg hCL_pos.le 3)) hrpow2_pos.le,
                    Real.mul_rpow hCM_pos.le (pow_nonneg hCL_pos.le 3),
                    ← Real.rpow_natCast C_L 3, ← Real.rpow_mul hCL_pos.le,
                    ← Real.rpow_mul hj3_pos.le]
                  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCM_rpow_pos.le hCL_rpow_pos.le)
                  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ j + 3)) (by nlinarith)
              _ = _ := by
                  rw [show Q0 + j + 1 = (Q0 + 1) + j by omega, pow_add, mul_pow]
                  congr 1; congr 1
                  rw [← Real.rpow_natCast (((j + 3 : ℕ) : ℝ) ^ (α / 2)) (Q0 + 1),
                    ← Real.rpow_mul hj3_pos.le]; push_cast; ring
          have hE_bd : ((eps_fn β B J j) ^ 2 * Real.exp (β * (B : ℝ) * J)) ^ α ≤
              ((4 + Real.exp μ) ^ 2 * Real.exp (β * (B : ℝ) * J)) ^ α *
                ((Real.exp 1 * μ + 1) ^ (2 * α) / ((j + 1 : ℕ) : ℝ) ^ (2 * α)) ^ j := by
            have h1 := heps_le j hj
            have heps_nn : 0 ≤ eps_fn β B J j := by dsimp only [eps_fn]; positivity
            have heB_nn : 0 ≤ Real.exp (β * (B : ℝ) * J) := (Real.exp_pos (β * (B : ℝ) * J)).le
            have h2 := Real.rpow_le_rpow (mul_nonneg (sq_nonneg (eps_fn β B J j)) heB_nn)
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ heps_nn h1 2) heB_nn) hα0.le
            refine h2.trans_eq ?_
            rw [mul_pow, show ((4 + Real.exp μ) ^ 2 * (((Real.exp 1 * μ + 1) / ((j + 1 : ℕ) : ℝ)) ^ j) ^ 2) *
                Real.exp (β * (B : ℝ) * J) =
                ((4 + Real.exp μ) ^ 2 * Real.exp (β * (B : ℝ) * J)) *
                (((Real.exp 1 * μ + 1) / ((j + 1 : ℕ) : ℝ)) ^ (2 * j)) by rw [← pow_mul, show j * 2 = 2 * j by ring]; ring,
                Real.mul_rpow (by positivity) (by positivity)]
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              show ((2 * j : ℕ) : ℝ) * α = (2 * α) * (j : ℝ) by push_cast; ring,
              Real.rpow_mul (by positivity), Real.rpow_natCast, Real.div_rpow (by positivity) (by positivity)]
          have hj3_le_3j1 : ((j + 3 : ℕ) : ℝ) ≤ 3 * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 3 ≤ 3 * (j + 1))
          have hpow_j : ((j + 3 : ℕ) : ℝ) ^ (α / 2) / ((j + 1 : ℕ) : ℝ) ^ (2 * α) ≤
              (3 : ℝ) ^ α / ((j + 1 : ℕ) : ℝ) ^ α := by
            have h1 : ((j + 3 : ℕ) : ℝ) ^ (α / 2) ≤ ((j + 3 : ℕ) : ℝ) ^ α :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ j + 3)) (by linarith)
            have h2 : ((j + 3 : ℕ) : ℝ) ^ α ≤ (3 : ℝ) ^ α * ((j + 1 : ℕ) : ℝ) ^ α := by
              rw [← Real.mul_rpow (by norm_num) hj1_pos.le]
              exact Real.rpow_le_rpow hj3_pos.le hj3_le_3j1 hα0.le
            have hden : ((j + 1 : ℕ) : ℝ) ^ (2 * α) = ((j + 1 : ℕ) : ℝ) ^ α * ((j + 1 : ℕ) : ℝ) ^ α := by
              rw [← Real.rpow_add hj1_pos]; congr 1; ring
            rw [hden]
            calc ((j + 3 : ℕ) : ℝ) ^ (α / 2) / (((j + 1 : ℕ) : ℝ) ^ α * ((j + 1 : ℕ) : ℝ) ^ α)
                ≤ ((3 : ℝ) ^ α * ((j + 1 : ℕ) : ℝ) ^ α) / (((j + 1 : ℕ) : ℝ) ^ α * ((j + 1 : ℕ) : ℝ) ^ α) :=
                  div_le_div_of_nonneg_right (h1.trans h2) (by positivity)
              _ = (3 : ℝ) ^ α / ((j + 1 : ℕ) : ℝ) ^ α := by
                  have hne : ((j + 1 : ℕ) : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hj1_pos α).ne'
                  field_simp [hne]; ring
          have hE_nn : 0 ≤ ((eps_fn β B J j) ^ 2 * Real.exp (β * (B : ℝ) * J)) ^ α :=
            Real.rpow_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) α
          have hM_rhs_nn : 0 ≤ (C_M ^ (1 - α) * C_L ^ (3 * (1 - α))) ^ (Q0 + 1) *
              ((j + 3 : ℕ) : ℝ) ^ ((Q0 + 1 : ℝ) * (α / 2)) *
              (C_M ^ (1 - α) * C_L ^ (3 * (1 - α)) * ((j + 3 : ℕ) : ℝ) ^ (α / 2)) ^ j :=
            mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hCM_rpow_pos.le hCL_rpow_pos.le) _)
              (Real.rpow_nonneg hj3_pos.le _))
              (pow_nonneg (mul_nonneg (mul_nonneg hCM_rpow_pos.le hCL_rpow_pos.le) (Real.rpow_nonneg hj3_pos.le _)) _)
          refine (mul_le_mul hM_bd hE_bd hE_nn hM_rhs_nn).trans ?_
          have hrearr :
              (C_M ^ (1 - α) * C_L ^ (3 * (1 - α))) ^ (Q0 + 1) * ((j + 3 : ℕ) : ℝ) ^ ((Q0 + 1 : ℝ) * (α / 2)) *
                (C_M ^ (1 - α) * C_L ^ (3 * (1 - α)) * ((j + 3 : ℕ) : ℝ) ^ (α / 2)) ^ j *
              (((4 + Real.exp μ) ^ 2 * Real.exp (β * (B : ℝ) * J)) ^ α *
                ((Real.exp 1 * μ + 1) ^ (2 * α) / ((j + 1 : ℕ) : ℝ) ^ (2 * α)) ^ j) =
              K_0 * ((j + 3 : ℕ) : ℝ) ^ ((Q0 + 1 : ℝ) * (α / 2)) *
                (C_M ^ (1 - α) * C_L ^ (3 * (1 - α)) * (Real.exp 1 * μ + 1) ^ (2 * α) *
                  (((j + 3 : ℕ) : ℝ) ^ (α / 2) / ((j + 1 : ℕ) : ℝ) ^ (2 * α))) ^ j := by
            simp only [K_0, ← mul_pow]; ring
          rw [hrearr]
          have hfac_nn : 0 ≤ C_M ^ (1 - α) * C_L ^ (3 * (1 - α)) * (Real.exp 1 * μ + 1) ^ (2 * α) :=
            mul_nonneg (mul_nonneg hCM_rpow_pos.le hCL_rpow_pos.le)
              (Real.rpow_nonneg (add_nonneg (mul_nonneg (Real.exp_pos 1).le (by dsimp only [μ]; positivity)) zero_le_one) _)
          have hbase_j_nn : 0 ≤ C_M ^ (1 - α) * C_L ^ (3 * (1 - α)) * (Real.exp 1 * μ + 1) ^ (2 * α) *
              (((j + 3 : ℕ) : ℝ) ^ (α / 2) / ((j + 1 : ℕ) : ℝ) ^ (2 * α)) :=
            mul_nonneg hfac_nn (div_nonneg (Real.rpow_nonneg hj3_pos.le _) (Real.rpow_nonneg hj1_pos.le _))
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_j_nn ?_ j) (mul_nonneg hK0_pos.le (Real.rpow_nonneg hj3_pos.le _))
          exact (mul_le_mul_of_nonneg_left hpow_j hfac_nn).trans_eq (by dsimp only [C_base]; ring)
        -- For large `j ≥ j_start`, `C_base / (j + 1)^α ≤ 1/4` and `(j + 3)^((Q0+1)*(α/2)) ≤ 2^j`,
        -- giving `a_fn j ≤ K_0 * (1/2)^j`!
        let j_c : ℕ := max 1 (Nat.ceil ((4 * C_base) ^ (1 / α)))
        have hlim_sub : Tendsto (fun j : ℕ => ((j + 3 : ℕ) : ℝ) ^ ((Q0 + 1 : ℝ) * (α / 2)) * (1 / 2 : ℝ) ^ j)
            atTop (nhds 0) := by
          have ht := (tendsto_pow_const_mul_const_pow_of_lt_one (Nat.ceil ((Q0 + 1 : ℝ) * (α / 2)))
            (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 3)
          have ht8 : Tendsto (fun j : ℕ => 8 * (((j + 3 : ℕ) : ℝ) ^ Nat.ceil ((Q0 + 1 : ℝ) * (α / 2)) *
              (1 / 2 : ℝ) ^ (j + 3))) atTop (nhds 0) := by
            simpa [Function.comp_def] using ht.const_mul 8
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht8
            (Filter.Eventually.of_forall fun _ => by positivity) ?_
          filter_upwards with j
          have hpow := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ j + 3) : (1 : ℝ) ≤ ((j + 3 : ℕ) : ℝ))
            (Nat.le_ceil ((Q0 + 1 : ℝ) * (α / 2)))
          rw [Real.rpow_natCast] at hpow
          calc ((j + 3 : ℕ) : ℝ) ^ ((Q0 + 1 : ℝ) * (α / 2)) * (1 / 2 : ℝ) ^ j
              ≤ ((j + 3 : ℕ) : ℝ) ^ Nat.ceil ((Q0 + 1 : ℝ) * (α / 2)) * (1 / 2 : ℝ) ^ j :=
                mul_le_mul_of_nonneg_right hpow (by positivity)
            _ = 8 * (((j + 3 : ℕ) : ℝ) ^ Nat.ceil ((Q0 + 1 : ℝ) * (α / 2)) * (1 / 2 : ℝ) ^ (j + 3)) := by
                rw [pow_add]; ring
        obtain ⟨j_d, hj_d⟩ := (Metric.tendsto_atTop.mp hlim_sub) 1 zero_lt_one
        let j_start := max j_c j_d
        refine (summable_nat_add_iff j_start).mp ?_
        have hdom : ∀ j : ℕ, a_fn β B d k J (j + j_start) ≤ (K_0 * (2 : ℝ) ^ j_start) * (1 / 2 : ℝ) ^ j := by
          intro j
          set k_idx := j + j_start
          have hk_ge_jc : j_c ≤ k_idx := (le_max_left _ _).trans (Nat.le_add_left _ _)
          have hk_ge_jd : j_d ≤ k_idx := (le_max_right _ _).trans (Nat.le_add_left _ _)
          have hk1 : 1 ≤ k_idx := (le_max_left 1 _).trans hk_ge_jc
          have hc_le : C_base / ((k_idx + 1 : ℕ) : ℝ) ^ α ≤ 1 / 4 := by
            have h1 : (4 * C_base) ^ (1 / α) ≤ ((k_idx + 1 : ℕ) : ℝ) :=
              (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right 1 _).trans hk_ge_jc).trans (Nat.le_succ _))
            have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg (by norm_num) hCbase_pos.le) _) h1 hα0.le
            rw [← Real.rpow_mul (mul_nonneg (by norm_num) hCbase_pos.le), one_div_mul_cancel hα0.ne', Real.rpow_one] at h2
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          have hd_le : ((k_idx + 3 : ℕ) : ℝ) ^ ((Q0 + 1 : ℝ) * (α / 2)) * (1 / 2 : ℝ) ^ k_idx ≤ 1 := by
            have hd := hj_d k_idx hk_ge_jd
            rw [Real.dist_eq, sub_zero] at hd
            exact (le_abs_self _).trans hd.le
          calc a_fn β B d k J k_idx
              ≤ K_0 * ((k_idx + 3 : ℕ) : ℝ) ^ ((Q0 + 1 : ℝ) * (α / 2)) * (1 / 4 : ℝ) ^ k_idx :=
                (hbase_le k_idx hk1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hCbase_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hc_le _) (mul_nonneg hK0_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
            _ = K_0 * (((k_idx + 3 : ℕ) : ℝ) ^ ((Q0 + 1 : ℝ) * (α / 2)) * (1 / 2 : ℝ) ^ k_idx) * (1 / 2 : ℝ) ^ k_idx := by
                rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, mul_pow]; ring
            _ ≤ K_0 * 1 * (1 / 2 : ℝ) ^ k_idx :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le hK0_pos.le) (pow_nonneg (by norm_num) _)
            _ = K_0 * (1 / 2 : ℝ) ^ (j + j_start) := by ring
            _ ≤ (K_0 * (2 : ℝ) ^ j_start) * (1 / 2 : ℝ) ^ j := by
                rw [pow_add]
                have h2p : (1 / 2 : ℝ) ^ j_start ≤ (2 : ℝ) ^ j_start :=
                  pow_le_pow_left₀ (by norm_num) (by norm_num) j_start
                nlinarith [mul_nonneg hK0_pos.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j)]
        exact Summable.of_nonneg_of_le (fun j => ha_nn _) hdom
          ((summable_geometric_two).mul_left (K_0 * (2 : ℝ) ^ j_start))
      -- Combine shells: `∑_i p_i^α ≤ (M_0)^{1-α} + ∑' j, a_fn j`.
      have hsum_rpow : ∑ i : SubSpace H.siteDim L × SubSpace H.siteDim L,
          ((purifiedMarginalLL_isHermitian (H.bipartOp L) β).eigenvalues i) ^ α ≤
          (M_fn β B d k J 0 : ℝ) ^ (1 - α) + ∑' j : ℕ, a_fn β B d k J j := by
        -- Define disjoint shells `T_0 := S_top 0`, `T_{j+1} := S_top (j+1) \ (⋃_{r ≤ j} S_top r)`.
        -- Apply Hölder on each shell: `∑_{i ∈ T_0} p_i^α ≤ |T_0|^{1-α} ≤ M_0^{1-α}`,
        -- and `∑_{i ∈ T_{j+1}} p_i^α ≤ |T_{j+1}|^{1-α} (∑_{i ∈ T_{j+1}} p_i)^α ≤ M_{j+1}^{1-α} (∑_{i ∈ (S_top j)ᶜ} p_i)^α ≤ a_fn j`!
        have hholder : ∀ (s : Finset (SubSpace H.siteDim L × SubSpace H.siteDim L))
            (p : SubSpace H.siteDim L × SubSpace H.siteDim L → ℝ),
            (∀ i, 0 ≤ p i) →
            ∑ i ∈ s, (p i) ^ α ≤ (s.card : ℝ) ^ (1 - α) * (∑ i ∈ s, p i) ^ α := fun s p hp => by
          by_cases hne : s.Nonempty
          · have hcp : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
            have hj := (Real.concaveOn_rpow hα0.le (by linarith : α ≤ 1)).le_map_sum
              (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (p := p)
              (fun _ _ => inv_nonneg.mpr hcp.le)
              (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcp.ne'])
              (fun i _ => hp i)
            simp only [smul_eq_mul, ← Finset.mul_sum] at hj
            have h1 := mul_le_mul_of_nonneg_left hj hcp.le
            rw [← mul_assoc, mul_inv_cancel₀ hcp.ne', one_mul] at h1
            refine h1.trans_eq ?_
            rw [Real.mul_rpow (inv_nonneg.mpr hcp.le) (Finset.sum_nonneg fun i _ => hp i),
              Real.inv_rpow hcp.le, ← Real.rpow_neg hcp.le, ← mul_assoc]
            congr 1
            conv_lhs => arg 1; rw [← Real.rpow_one (s.card : ℝ)]
            rw [← Real.rpow_add hcp, sub_eq_add_neg]
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            simp [hne, Real.zero_rpow (by linarith : 1 - α ≠ 0), Real.zero_rpow hα0.ne']
        -- Every positive eigenvalue belongs to some `S_top j` since `eps_fn j → 0`!
        let p := (purifiedMarginalLL_isHermitian (H.bipartOp L) β).eigenvalues
        have hp_nn : ∀ i, 0 ≤ p i := purifiedMarginalLL_eigs_nonneg (H.bipartOp_isHermitian L) β
        have hp_sum : ∑ i, p i = 1 := purifiedMarginalLL_eigs_sum (H.bipartOp_isHermitian L) β
        let acc : ℕ → Finset (SubSpace H.siteDim L × SubSpace H.siteDim L) :=
          Nat.rec (S_top 0) (fun j s => s ∪ S_top (j + 1))
        have hshell : ∀ N : ℕ,
            ∑ i ∈ acc N, (p i) ^ α ≤
              (M_fn β B d k J 0 : ℝ) ^ (1 - α) + ∑ j ∈ Finset.range N, a_fn β B d k J j := by
          intro N; induction N with
          | zero =>
            refine (hholder (S_top 0) p hp_nn).trans ?_
            have hle1 : ∑ i ∈ S_top 0, p i ≤ 1 :=
              (Finset.sum_le_univ_sum_of_nonneg hp_nn).trans_eq hp_sum
            calc ((S_top 0).card : ℝ) ^ (1 - α) * (∑ i ∈ S_top 0, p i) ^ α
                ≤ (M_fn β B d k J 0 : ℝ) ^ (1 - α) * 1 ^ α :=
                    mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hS_card 0) (by linarith))
                      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => hp_nn i) hle1 hα0.le)
                      (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => hp_nn i) _) (by positivity)
              _ = (M_fn β B d k J 0 : ℝ) ^ (1 - α) := by simp
              _ = _ := by simp
          | succ N ih =>
            have hdisj : Disjoint (acc N) (S_top (N + 1) \ acc N) := Finset.disjoint_sdiff
            have hunion : acc (N + 1) = acc N ∪ (S_top (N + 1) \ acc N) :=
              (Finset.union_sdiff_self_eq_union).symm
            rw [hunion, Finset.sum_union hdisj, Finset.sum_range_succ]
            have hsub_compl : S_top (N + 1) \ acc N ⊆ (S_top N)ᶜ := by
              intro i hi
              have hnot := (Finset.mem_sdiff.mp hi).2
              refine Finset.mem_compl.mpr fun hm => hnot ?_
              cases N with
              | zero => exact hm
              | succ k => exact Finset.mem_union_right _ hm
            have hstep : ∑ i ∈ S_top (N + 1) \ acc N, (p i) ^ α ≤ a_fn β B d k J N := by
              refine (hholder _ p hp_nn).trans ?_
              have hcard_le : ((S_top (N + 1) \ acc N).card : ℝ) ≤ (M_fn β B d k J (N + 1) : ℝ) := by
                exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (hS_card (N + 1))
              have hmass_le : ∑ i ∈ S_top (N + 1) \ acc N, p i ≤
                  (eps_fn β B J N) ^ 2 * Real.exp (β * (B : ℝ) * J) :=
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_compl fun _ _ _ => hp_nn _).trans (hS_tail N)
              exact mul_le_mul
                (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le (by linarith))
                (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => hp_nn i) hmass_le hα0.le)
                (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => hp_nn i) _) (by positivity)
            linarith
        have heps_tendsto : Tendsto (eps_fn β B J) atTop (nhds 0) := by
          have h1 : Tendsto (fun j => 4 * (Real.exp 1 * μ / (Q_fn β B J j : ℝ)) ^ Q_fn β B J j) atTop (nhds 0) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 4) ?_ ?_
            · filter_upwards with j; positivity
            · filter_upwards with j
              have hQge : 4 * Real.exp 1 * β * (B : ℝ) * J ≤ (Q_fn β B J j : ℝ) := by
                have h1' : Nat.ceil (4 * Real.exp 1 * β * (B : ℝ) * J) ≤ Q_fn β B J j := by
                  simp only [Q_fn, Q0_fn]; omega
                exact (Nat.le_ceil _).trans (by exact_mod_cast h1')
              have hQpos : (0 : ℝ) < (Q_fn β B J j : ℝ) := by
                simp only [Q_fn, Q0_fn]; exact_mod_cast (by omega : 0 < max 1 _ + j)
              have hrat : Real.exp 1 * μ / (Q_fn β B J j : ℝ) ≤ 1 / 2 := by
                rw [div_le_div_iff₀ hQpos (by norm_num)]
                simp only [μ]; linarith
              have hjle : j ≤ Q_fn β B J j := by simp only [Q_fn]; omega
              rw [← inv_pow, ← one_div]
              exact mul_le_mul_of_nonneg_left
                ((pow_le_pow_left₀ (by positivity) hrat _).trans
                  (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hjle)) (by norm_num)
          have h2 : Tendsto (fun j => Real.exp μ * (1 / 2 : ℝ) ^ U_fn β B J j) atTop (nhds 0) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (Real.exp μ)) ?_ ?_
            · filter_upwards with j; positivity
            · filter_upwards with j
              have hUge : j ≤ U_fn β B J j := by
                -- Since `Real.log 2 > 1/2` and `2 / α > 4`, `(2 / α) * (j + 1) * log(j + 2) ≥ j`!
                have hprod_ge : (j : ℝ) ≤ (2 / α) * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ) := by
                  have hl2 : (1 / 2 : ℝ) ≤ Real.log ((j + 2 : ℕ) : ℝ) := by
                    have h2le : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j + 2)
                    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
                      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
                      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
                        rw [Real.exp_neg] at h1
                        have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
                        rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul; linarith
                      exact (Real.le_log_iff_exp_le (by norm_num)).mpr h2
                    exact hlog2.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2le)
                  have h2a : (4 : ℝ) ≤ 2 / α := (le_div_iff₀ hα0).mpr (by linarith)
                  have hj1 : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
                  have hj1_nn : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
                  calc (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := hj1
                    _ ≤ (4 : ℝ) * ((j + 1 : ℕ) : ℝ) * (1 / 2) := by linarith
                    _ ≤ (2 / α) * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ) :=
                        mul_le_mul (mul_le_mul_of_nonneg_right h2a hj1_nn) hl2 (by norm_num) (mul_nonneg (by linarith) hj1_nn)
                have hceil : j ≤ Nat.ceil ((2 / α) * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) :=
                  Nat.cast_le (α := ℝ).mp (hprod_ge.trans (Nat.le_ceil _))
                simp only [U_fn]; omega
              rw [← inv_pow, ← one_div]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hUge) (Real.exp_pos _).le
          simpa [eps_fn] using h1.add h2
        -- Since `S_pos = {i | p i > 0}` is finite, choose `N` large enough that `∑_{i ∈ (S_top N)ᶜ} p_i < min_{i ∈ S_pos} p_i`,
        -- forcing `S_pos ⊆ S_top N ⊆ acc N`!
        let S_pos : Finset (SubSpace H.siteDim L × SubSpace H.siteDim L) :=
          Finset.univ.filter fun i => 0 < p i
        have hS_pos_ne : S_pos.Nonempty := by
          by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
          have : ∑ i, p i = 0 := Finset.sum_eq_zero fun i _ =>
            le_antisymm (by
              by_contra hgt; push_neg at hgt
              have : i ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
              simp [h] at this) (hp_nn i)
          linarith
        obtain ⟨i0, hi0, hmin_p⟩ := Finset.exists_min_image S_pos p hS_pos_ne
        have hp_min_pos : 0 < p i0 := (Finset.mem_filter.mp hi0).2
        have ht_zero : Tendsto (fun j => (eps_fn β B J j) ^ 2 * Real.exp (β * (B : ℝ) * J)) atTop (nhds 0) := by
          simpa using (heps_tendsto.pow 2).mul_const (Real.exp (β * (B : ℝ) * J))
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht_zero) (p i0) hp_min_pos
        have htail_lt : ∑ i ∈ (S_top N)ᶜ, p i < p i0 := by
          have hd := hN N le_rfl; rw [Real.dist_eq, sub_zero] at hd
          exact (hS_tail N).trans_lt ((le_abs_self _).trans_lt hd)
        have hsub_pos : S_pos ⊆ acc N := fun i hi => by
          have hmem : i ∈ S_top N := by
            by_contra hnt
            have := Finset.single_le_sum (f := p) (fun j _ => hp_nn j) (Finset.mem_compl.mpr hnt)
            linarith [hmin_p i hi]
          cases N with
          | zero => exact hmem
          | succ k => exact Finset.mem_union_right _ hmem
        have hfull_eq : ∑ i, (p i) ^ α = ∑ i ∈ acc N, (p i) ^ α :=
          (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
            have hz : p i = 0 := le_antisymm (by
              by_contra hgt; push_neg at hgt
              exact hi (hsub_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))) (hp_nn i)
            rw [hz, Real.zero_rpow hα0.ne']).symm
        rw [hfull_eq]
        refine (hshell N).trans (add_le_add_left ?_ _)
        exact sum_le_hasSum (Finset.range N) (fun j _ =>
          mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (Real.rpow_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) _)) hsummable.hasSum
      -- Take `log / (1 - α)`!
      unfold purifiedRenyi renyiEntropy
      rw [if_neg (by linarith : α ≠ 1)]
      have hsum_pos : 0 < ∑ i, ((purifiedMarginalLL_isHermitian (H.bipartOp L) β).eigenvalues i) ^ α := by
        obtain ⟨i0, hi0⟩ : ∃ i, 0 < (purifiedMarginalLL_isHermitian (H.bipartOp L) β).eigenvalues i := by
          by_contra h; push_neg at h
          have : ∑ i, (purifiedMarginalLL_isHermitian (H.bipartOp L) β).eigenvalues i ≤ 0 :=
            Finset.sum_nonpos fun i _ => h i
          linarith [purifiedMarginalLL_eigs_sum (H.bipartOp_isHermitian L) β]
        exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi0 α)
          (Finset.single_le_sum
            (f := fun i => ((purifiedMarginalLL_isHermitian (H.bipartOp L) β).eigenvalues i) ^ α)
            (fun i _ => Real.rpow_nonneg (purifiedMarginalLL_eigs_nonneg (H.bipartOp_isHermitian L) β i) α)
            (Finset.mem_univ i0))
      exact div_le_div_of_nonneg_right (Real.log_le_log hsum_pos hsum_rpow) (by linarith)

end HighTemp

end PurifiedGibbs

