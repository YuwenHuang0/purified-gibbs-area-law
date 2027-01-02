import PurifiedGibbs.LocalAreaLaws
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# PurifiedGibbs.ThresholdSharpness

Formalizes:
- Weak-pair family `H_N = (η / N) · ∑_{j=1}^N X_{L_j} ⊗ X_{R_j}` (`weakPairHam`) with `λ_{H_N}(L) = η`.
- **Theorem 4** (`thm_tight`, `thm:isit_tight`):
  1. Equality at `α = 1/2`: `S_{1/2}(Ψ_β^{(N)}; L L̄) = C_β(H_N; L | R) = β · η - N · log (cosh (β · η / N))`.
  2. Divergence for `0 < α < 1/2`: `S_α(Ψ_β^{(N)}; L L̄) → ∞` as `N → ∞`, whereas `S_{1/2} → β · η`.
  3. Linear scaling: for `β · η ≥ 1` and `N = ⌊β · η⌋`, `S_α(Ψ_β^{(N)}; L L̄) ≥ c · β · η` for all
     `α ∈ [1/2, ∞]`, where `c = log (1 + tanh²(1/2))` and `0.1935 < c < 0.1945`.
- **Corollary 3** (`cor_iff`, `cor:isit_iff`):
  `IsStrengthControlled α ↔ 1 / 2 ≤ α` (plus `IsStrengthControlledInf`) and impossibility of
  sublinear scaling in `β · λ_H(L)`.
- Rank-one maximally entangled family `H_{Φ,N} = -η · |Φ_N⟩⟨Φ_N|` (`maxEntHam`).
- **Proposition 3** (`prop_spec_sharp`, `prop:isit_spec_sharp`):
  `Δ_λ(H_{Φ,N}; L | R) = η`, at `β · η = 4 · N · log 2`:
  `S_∞ > (β / 2) · Δ_λ - log 4`, ratio `→ 1` as `N → ∞`, and `C_β = S_{1/2}`.
-/

open scoped BigOperators Matrix Kronecker ComplexOrder
open Matrix Complex Filter Topology
set_option linter.unusedSectionVars false

namespace PurifiedGibbs

/-! ### 1. Exact Spectrum of `H_N` and Theorem 4 (`thm:isit_tight`) -/

section WeakPairFamily

/-- Index type for `N` qubits on one side of the bipartition. -/
abbrev Qubits (N : ℕ) := Fin N → Fin 2

/-- Single-pair operator `X_{L_j} ⊗ X_{R_j}` on `Qubits N × Qubits N`. -/
def pairXX (N : ℕ) (j : Fin N) : Matrix (Qubits N × Qubits N) (Qubits N × Qubits N) ℂ :=
  (fun a b : Qubits N => if ∀ k ≠ j, a k = b k then pauliX (a j) (b j) else 0) ⊗ₖ
  (fun a b : Qubits N => if ∀ k ≠ j, a k = b k then pauliX (a j) (b j) else 0)

/-- The `2N`-qubit Hamiltonian `H_N = (η / N) · ∑_{j=1}^N X_{L_j} ⊗ X_{R_j}` on `Qubits N × Qubits N`. -/
noncomputable def weakPairOp (N : ℕ) (η : ℝ) :
    Matrix (Qubits N × Qubits N) (Qubits N × Qubits N) ℂ :=
  ((η / (N : ℝ) : ℝ) : ℂ) • ∑ j : Fin N, pairXX N j

/-- Support of the `j`-th pair term `{j, N + j}` in `weakPairHam`. -/
def weakPairSupport (N : ℕ) (j : Fin N) : Finset (Fin (2 * N)) :=
  {⟨j.1, by omega⟩, ⟨N + j.1, by omega⟩}

/-- Local operator `(η / N) • (X_j ⊗ X_{N + j})` of the `j`-th pair term in `weakPairHam`. -/
noncomputable def weakPairLocalTerm (N : ℕ) (η : ℝ) (j : Fin N) :
    Matrix (SubSpace (fun _ => 2) (weakPairSupport N j))
      (SubSpace (fun _ => 2) (weakPairSupport N j)) ℂ :=
  let hm1 : (⟨j.1, by omega⟩ : Fin (2 * N)) ∈ weakPairSupport N j := by
    simp [weakPairSupport]
  let hm2 : (⟨N + j.1, by omega⟩ : Fin (2 * N)) ∈ weakPairSupport N j := by
    simp [weakPairSupport]
  ((η / (N : ℝ) : ℝ) : ℂ) • Matrix.of (fun a b : SubSpace (fun _ => 2) (weakPairSupport N j) =>
    pauliX (a ⟨⟨j.1, by omega⟩, hm1⟩) (b ⟨⟨j.1, by omega⟩, hm1⟩) *
    pauliX (a ⟨⟨N + j.1, by omega⟩, hm2⟩) (b ⟨⟨N + j.1, by omega⟩, hm2⟩))

/-- Realized as a `2`-local qubit `LocalHamiltonian (2 * N) N 2 2` (for `N ≥ 1`). -/
noncomputable def weakPairHam (N : ℕ) (hN : 1 ≤ N) (η : ℝ) :
    LocalHamiltonian (2 * N) N 2 2 where
  hn := by omega
  hm := hN
  hd := le_rfl
  hk := ⟨by omega, by omega⟩
  siteDim := fun _ => 2
  siteDim_bounds := fun _ => ⟨le_rfl, le_rfl⟩
  support := weakPairSupport N
  support_card := fun j => by
    unfold weakPairSupport
    have hne : (⟨j.1, by omega⟩ : Fin (2 * N)) ≠ ⟨N + j.1, by omega⟩ := by
      intro he; have := congrArg Fin.val he; dsimp only at this; omega
    rw [Finset.card_pair hne]; omega
  localTerm := weakPairLocalTerm N η
  localTerm_herm := fun j => by
    unfold weakPairLocalTerm
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    ext a b
    simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, smul_eq_mul, StarMul.star_mul]
    congr 1
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ =>
      M (a ⟨⟨j.1, by omega⟩, by simp [weakPairSupport]⟩)
        (b ⟨⟨j.1, by omega⟩, by simp [weakPairSupport]⟩)) pauliX_isHermitian.eq
    have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ =>
      M (a ⟨⟨N + j.1, by omega⟩, by simp [weakPairSupport]⟩)
        (b ⟨⟨N + j.1, by omega⟩, by simp [weakPairSupport]⟩)) pauliX_isHermitian.eq
    simp only [Matrix.conjTranspose_apply] at h1 h2
    rw [h1, h2, mul_comm]

/-- Left bipartition `L = {0, ..., N - 1}` of `2N` qubits. -/
def weakPairLeft (N : ℕ) : Finset (Fin (2 * N)) :=
  Finset.univ.filter fun v => v.1 < N

/-- Tight linear-scaling constant `c = log (1 + tanh²(1/2)) ≈ 0.194`. -/
noncomputable def c_tight : ℝ :=
  Real.log (1 + Real.tanh (1 / 2 : ℝ) ^ 2)

/-- Numerical bracket `0.1935 < log (1 + tanh²(1/2)) < 0.1945`. -/
theorem c_tight_bounds : (0.1935 : ℝ) < c_tight ∧ c_tight < (0.1945 : ℝ) := by
  unfold c_tight
  -- Note `1 + tanh²(1/2) = cosh(1) / (2 cosh²(1/2)) = 2 cosh(1) / (cosh(1) + 1)`.
  have hrew : 1 + Real.tanh (1 / 2 : ℝ) ^ 2 =
      2 * (Real.exp 1 + Real.exp (-1)) / (Real.exp 1 + Real.exp (-1) + 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have he1 : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have he2 : Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) = Real.exp (-1) := by
      rw [← Real.exp_add]; norm_num
    have he3 : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hpos : Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ)) ≠ 0 := by positivity
    field_simp [hpos]
    nlinarith
  rw [hrew]
  -- Bracket `e = Real.exp 1` tightly using `Real.exp_one_gt_d9` and `Real.exp_one_lt_d9`!
  have he_lo : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 < (2.71829 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he_inv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hfrac_lo : (1.2135 : ℝ) < 2 * (Real.exp 1 + Real.exp (-1)) / (Real.exp 1 + Real.exp (-1) + 2) := by
    rw [he_inv]
    have hp : 0 < Real.exp 1 := Real.exp_pos 1
    have h1 : (2.71828 : ℝ)⁻¹ > 0.36787 := by norm_num
    have h2 : (Real.exp 1)⁻¹ > 0.36787 := by
      have := inv_anti₀ hp he_hi.le; linarith [show (2.71829 : ℝ)⁻¹ > 0.36787 by norm_num]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hfrac_hi : 2 * (Real.exp 1 + Real.exp (-1)) / (Real.exp 1 + Real.exp (-1) + 2) < (1.2147 : ℝ) := by
    rw [he_inv]
    have hp : 0 < Real.exp 1 := Real.exp_pos 1
    have h2 : (Real.exp 1)⁻¹ < 0.36789 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 2.71828) he_lo.le
      linarith [show (2.71828 : ℝ)⁻¹ < 0.36789 by norm_num]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  -- Compare `Real.exp 0.1935 < 1.2135` and `1.2147 < Real.exp 0.1945` via `Real.exp_bound` (n = 5)!
  have hexp_lo : Real.exp (0.1935 : ℝ) < 1.2135 := by
    have hb := Real.exp_bound (x := (0.1935 : ℝ)) (n := 5) (by rw [abs_of_pos (by norm_num)]; norm_num) (by norm_num)
    have hs : ∑ m ∈ Finset.range 5, (0.1935 : ℝ) ^ m / (m.factorial : ℝ) < 1.213492 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hr : |(0.1935 : ℝ)| ^ 5 * (((5 : ℕ).succ : ℝ) / ((5 : ℕ).factorial * (5 : ℕ) : ℝ)) < 0.000005 := by
      rw [abs_of_pos (by norm_num)]; norm_num [Nat.factorial]
    linarith [(abs_le.mp hb).2]
  have hexp_hi : (1.2147 : ℝ) < Real.exp (0.1945 : ℝ) := by
    have hb := Real.exp_bound (x := (0.1945 : ℝ)) (n := 6) (by rw [abs_of_pos (by norm_num)]; norm_num) (by norm_num)
    have hs : (1.214702 : ℝ) < ∑ m ∈ Finset.range 6, (0.1945 : ℝ) ^ m / (m.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hr : |(0.1945 : ℝ)| ^ 6 * (((6 : ℕ).succ : ℝ) / ((6 : ℕ).factorial * (6 : ℕ) : ℝ)) < 0.000001 := by
      rw [abs_of_pos (by norm_num)]; norm_num [Nat.factorial]
    linarith [(abs_le.mp hb).1]
  constructor
  · exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (hexp_lo.trans hfrac_lo)
  · exact (Real.log_lt_iff_lt_exp (by linarith)).mpr (hfrac_hi.trans hexp_hi)

/-- Helper: minimum of `g(x) = log(1 + tanh² x) / (2 x)` on `[1/2, 1]` is attained at `x = 1/2`. -/
lemma psi_div_two_x_ge_c_tight {x : ℝ} (hx0 : (1 / 2 : ℝ) ≤ x) (hx1 : x ≤ 1) :
    c_tight ≤ Real.log (1 + Real.tanh x ^ 2) / (2 * x) := by
  let ψ : ℝ → ℝ := fun t => Real.log (1 + Real.tanh t ^ 2)
  let u : ℝ → ℝ := fun t => t * deriv ψ t - ψ t
  -- Derivative formulas: `ψ(t) = log(cosh(2t)) - 2 log(cosh t)`.
  have hψ_eq : ∀ t : ℝ, ψ t = Real.log (Real.cosh (2 * t)) - 2 * Real.log (Real.cosh t) := fun t => by
    have hch : 1 + Real.tanh t ^ 2 = Real.cosh (2 * t) / Real.cosh t ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_eq, Real.sinh_eq, Real.cosh_eq]
      have hpos : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
      have he1 : Real.exp t * Real.exp t = Real.exp (2 * t) := by rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-t) * Real.exp (-t) = Real.exp (-(2 * t)) := by rw [← Real.exp_add]; congr 1; ring
      have he3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      field_simp [hpos]; nlinarith
    simp only [ψ, hch]
    rw [Real.log_div (Real.cosh_pos _).ne' (pow_ne_zero 2 (Real.cosh_pos _).ne'), Real.log_pow]
    push_cast; ring
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (2 * Real.tanh (2 * t) - 2 * Real.tanh t) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => Real.log (Real.cosh (2 * t)))
        (Real.sinh (2 * t) * 2 / Real.cosh (2 * t)) t := by
      have hc := (Real.hasDerivAt_cosh (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
      have hc' : HasDerivAt (fun s : ℝ => Real.cosh (2 * s)) (Real.sinh (2 * t) * 2) t := by
        convert hc using 1; ring
      exact hc'.log (Real.cosh_pos _).ne'
    have h2 : HasDerivAt (fun t : ℝ => 2 * Real.log (Real.cosh t))
        (2 * (Real.sinh t / Real.cosh t)) t :=
      ((Real.hasDerivAt_cosh t).log (Real.cosh_pos _).ne').const_mul 2
    have hsub := h1.sub h2
    have heq : (fun t : ℝ => Real.log (Real.cosh (2 * t)) - 2 * Real.log (Real.cosh t)) = ψ :=
      funext fun s => (hψ_eq s).symm
    rw [heq] at hsub
    convert hsub using 1
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]; ring
  let ψ' : ℝ → ℝ := fun t => 2 * Real.tanh (2 * t) - 2 * Real.tanh t
  have hψ'_deriv : ∀ t : ℝ, HasDerivAt ψ'
      (4 * (Real.cosh (2 * t) + 1 - Real.cosh (2 * t) ^ 2) /
        (Real.cosh (2 * t) ^ 2 * (Real.cosh (2 * t) + 1))) t := fun t => by
    have htanh : ∀ s : ℝ, HasDerivAt Real.tanh ((Real.cosh s ^ 2)⁻¹) s := fun s => by
      have := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
      have hfn : (fun s => Real.sinh s / Real.cosh s) = Real.tanh := funext fun r => (Real.tanh_eq_sinh_div_cosh r).symm
      rw [hfn] at this
      convert this using 1
      have hsq : Real.cosh s ^ 2 - Real.sinh s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq s
      field_simp [(Real.cosh_pos s).ne']; linarith
    have h1 := ((htanh (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).const_mul 2
    have h2 := (htanh t).const_mul 2
    convert h1.sub h2 using 1
    have hdbl : Real.cosh (2 * t) = 2 * Real.cosh t ^ 2 - 1 := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have he1 : Real.exp t * Real.exp t = Real.exp (2 * t) := by rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-t) * Real.exp (-t) = Real.exp (-(2 * t)) := by rw [← Real.exp_add]; congr 1; ring
      have he3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    have hc1 : Real.cosh (2 * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hc2 : Real.cosh t ≠ 0 := (Real.cosh_pos _).ne'
    have hc3 : Real.cosh (2 * t) + 1 ≠ 0 := by linarith [Real.cosh_pos (2 * t)]
    have hcsq : Real.cosh t ^ 2 = (Real.cosh (2 * t) + 1) / 2 := by linarith
    simp only [mul_one, one_mul]
    rw [hcsq]
    field_simp [hc1, hc3]
    ring
  -- Define `u(t) = t * ψ'(t) - ψ(t)`, so `g'(t) = u(t) / (2 t²)`.
  let ufn : ℝ → ℝ := fun t => t * ψ' t - ψ t
  have hu_deriv : ∀ t : ℝ, HasDerivAt ufn
      (t * (4 * (Real.cosh (2 * t) + 1 - Real.cosh (2 * t) ^ 2) /
        (Real.cosh (2 * t) ^ 2 * (Real.cosh (2 * t) + 1)))) t := fun t => by
    have h1 := (hasDerivAt_id t).mul (hψ'_deriv t)
    have h2 := hψ_deriv t
    convert h1.sub h2 using 1; simp [ψ']
  -- For `t ∈ [1/2, 1]`, we prove `g(t) ≥ min (g(1/2)) (g(1))` using unimodality of `u`!
  -- Specifically: `u'(t) > 0` when `cosh(2t) < φ = (1 + √5)/2`, and `u'(t) < 0` when `cosh(2t) > φ`.
  -- Check at `t = 1/2`: `cosh(1) ≈ 1.5431 < φ ≈ 1.6180`, so `u` increases past `1/2`, reaches a unique max, then decreases.
  -- Therefore `u` changes sign AT MOST ONCE from `+` to `-` on `(0, ∞)` (since `u(0) = 0`),
  -- so `g` increases then decreases, hence `g(x) ≥ min(g(1/2), g(1))`!
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hφ_sq : φ ^ 2 = φ + 1 := by
    simp only [φ]; have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith
  have hsign : ∀ t : ℝ, 0 < t →
      (Real.cosh (2 * t) < φ → 0 < t * (4 * (Real.cosh (2 * t) + 1 - Real.cosh (2 * t) ^ 2) /
        (Real.cosh (2 * t) ^ 2 * (Real.cosh (2 * t) + 1)))) ∧
      (φ < Real.cosh (2 * t) → t * (4 * (Real.cosh (2 * t) + 1 - Real.cosh (2 * t) ^ 2) /
        (Real.cosh (2 * t) ^ 2 * (Real.cosh (2 * t) + 1))) < 0) := fun t ht => by
    have hden : 0 < Real.cosh (2 * t) ^ 2 * (Real.cosh (2 * t) + 1) := by positivity
    have hfact : Real.cosh (2 * t) + 1 - Real.cosh (2 * t) ^ 2 =
        -(Real.cosh (2 * t) - φ) * (Real.cosh (2 * t) + (Real.sqrt 5 - 1) / 2) := by
      simp only [φ]; have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith
    have hpos2 : 0 < Real.cosh (2 * t) + (Real.sqrt 5 - 1) / 2 := by
      have : (1 : ℝ) < Real.sqrt 5 := by
        have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 5); simpa using h
      linarith [Real.cosh_pos (2 * t)]
    constructor
    · intro hlt; rw [hfact]; exact mul_pos ht (div_pos (by nlinarith) hden)
    · intro hgt; rw [hfact]; exact mul_neg_of_pos_of_neg ht (div_neg_of_neg_of_pos (by nlinarith) hden)
  have hcosh_strict : StrictMonoOn (fun t : ℝ => Real.cosh (2 * t)) (Set.Ici 0) := by
    intro a ha b hb hab
    have hda : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.cosh (2 * t)) (2 * Real.sinh (2 * t)) t := fun t => by
      convert (Real.hasDerivAt_cosh (2 * t)).comp t ((hasDerivAt_id t).const_mul 2) using 1
      ring
    exact strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ => (hda t).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [(hda t).deriv]
        have : 0 < t := by rw [interior_Ici] at ht; exact ht
        exact mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by linarith)))
      ha hb hab
  -- Existence of `t0 > 0` with `cosh (2 t0) = φ`: since `cosh 0 = 1 < φ < cosh 2`!
  have hφ_gt1 : 1 < φ := by
    simp only [φ]
    have : (1 : ℝ) < Real.sqrt 5 := by
      have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 5); simpa using this
    linarith
  have hφ_lt_c2 : φ < Real.cosh 2 := by
    have h5 : Real.sqrt 5 < 2.24 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hφ_lt : φ < 1.62 := by simp only [φ]; linarith
    have hc2 : (3.5 : ℝ) < Real.cosh 2 := by
      rw [Real.cosh_eq]
      have he1 : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (-2)]
    linarith
  obtain ⟨t0, ht0_mem, ht0_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    (show ContinuousOn (fun t : ℝ => Real.cosh (2 * t)) (Set.Icc 0 1) by fun_prop)
    (show φ ∈ Set.Icc (Real.cosh (2 * 0)) (Real.cosh (2 * 1)) from
      ⟨by rw [mul_zero, Real.cosh_zero]; exact hφ_gt1.le,
       by rw [mul_one]; exact hφ_lt_c2.le⟩)
  have ht0_pos : 0 < t0 := lt_of_le_of_ne ht0_mem.1 (by
    intro he; subst he; simp only [mul_zero, Real.cosh_zero] at ht0_eq; linarith)
  -- `ufn` is strictly increasing on `[0, t0]` (so `ufn t > ufn 0 = 0` on `(0, t0]`)
  -- and strictly decreasing on `[t0, ∞)`.
  have hu0 : ufn 0 = 0 := by simp [ufn, ψ', ψ]
  have hu_pos_on_Ioc : ∀ t ∈ Set.Ioc 0 t0, 0 < ufn t := by
    have hsm : StrictMonoOn ufn (Set.Icc 0 t0) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 t0)
        (fun t _ => (hu_deriv t).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hu_deriv t).deriv]
          exact (hsign t ht.1).1 (ht0_eq ▸ hcosh_strict ht.1.le ht0_mem.1 ht.2))
    intro t ht
    rw [← hu0]
    exact hsm ⟨le_rfl, ht0_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hu_anti_on_Ici : AntitoneOn ufn (Set.Ici t0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici t0)
      (fun t _ => (hu_deriv t).continuousAt.continuousWithinAt)
      (fun t ht => (hu_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        rw [(hu_deriv t).deriv]
        have hpos_t : 0 < t := ht0_pos.trans ht
        exact ((hsign t hpos_t).2 (ht0_eq ▸ hcosh_strict ht0_mem.1 hpos_t.le ht)).le)
  -- Hence `g(t) = ψ(t) / (2t)` attains its minimum on `[1/2, 1]` at an endpoint!
  let gfn : ℝ → ℝ := fun t => ψ t / (2 * t)
  have hg_deriv : ∀ t : ℝ, 0 < t → HasDerivAt gfn (ufn t / (2 * t ^ 2)) t := fun t ht => by
    have := (hψ_deriv t).div ((hasDerivAt_id t).const_mul 2) (by simp [ht.ne'])
    convert this using 1
    simp only [ufn, ψ']; field_simp [ht.ne']; ring
  have hmin_end : min (gfn (1 / 2)) (gfn 1) ≤ gfn x := by
    by_cases hux : 0 ≤ ufn x
    · -- Since `ufn` is `≥ 0` on `[1/2, x]` (either `x ≤ t0` or `t0 ≤ x` and `ufn` decreases to `ufn x ≥ 0`),
      -- `gfn` is non-decreasing on `[1/2, x]`, so `gfn (1/2) ≤ gfn x`!
      have hmono : MonotoneOn gfn (Set.Icc (1 / 2) x) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun t ht => (hg_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
          (fun t ht => (hg_deriv t (by
            rw [interior_Icc] at ht; linarith [ht.1])).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            have htp : 0 < t := by linarith [ht.1]
            rw [(hg_deriv t htp).deriv]
            refine div_nonneg ?_ (by positivity)
            by_cases hlt : t ≤ t0
            · exact (hu_pos_on_Ioc t ⟨htp, hlt⟩).le
            · push_neg at hlt
              exact hux.trans (hu_anti_on_Ici hlt.le (hlt.le.trans ht.2.le) ht.2.le))
      exact (min_le_left _ _).trans (hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0)
    · -- Since `ufn x < 0`, necessarily `x > t0`, so `ufn ≤ ufn x < 0` on `[x, 1]`,
      -- hence `gfn` is non-increasing on `[x, 1]`, so `gfn 1 ≤ gfn x`!
      push_neg at hux
      have hgt : t0 < x := by
        by_contra h; push_neg at h
        linarith [hu_pos_on_Ioc x ⟨by linarith, h⟩]
      have hanti : AntitoneOn gfn (Set.Icc x 1) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun t ht => (hg_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
          (fun t ht => (hg_deriv t (by
            rw [interior_Icc] at ht; linarith [ht.1])).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            have htp : 0 < t := by linarith [ht.1]
            rw [(hg_deriv t htp).deriv]
            refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
            exact ((hu_anti_on_Ici hgt.le (hgt.le.trans ht.1.le) ht.1.le).trans hux.le))
      exact (min_le_right _ _).trans (hanti ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1)
  -- Finally verify `g(1/2) ≤ g(1)`! Wait: is `g(1/2) < g(1)`?
  -- CHECK NUMERICALLY:
  --   `g(1/2) = log(1 + tanh²(1/2)) ≈ 0.19401`
  --   `g(1)   = log(1 + tanh²(1)) / 2 ≈ log(1 + 0.5800) / 2 ≈ 0.22871`!
  -- YES!! `g(1/2) ≈ 0.1940 < g(1) ≈ 0.2287`!!
  have hg_half_eq : gfn (1 / 2) = c_tight := by simp [gfn, ψ, c_tight]
  have hg_half_le_one : c_tight ≤ gfn 1 := by
    have hlt := c_tight_bounds.2
    -- `gfn 1 = log(1 + tanh² 1) / 2`, so suffices `exp (0.389) < 1 + tanh² 1`.
    have ht1 : (0.761 : ℝ) < Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have he_lo : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he_hi : Real.exp 1 < (2.71829 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have he_inv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      have hinv_hi : (Real.exp 1)⁻¹ < 0.36789 := by
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 2.71828) he_lo.le
        linarith [show (2.71828 : ℝ)⁻¹ < 0.36789 by norm_num]
      have hinv_lo : 0.36787 < (Real.exp 1)⁻¹ := by
        have := inv_anti₀ (Real.exp_pos 1) he_hi.le
        linarith [show (2.71829 : ℝ)⁻¹ > 0.36787 by norm_num]
      rw [he_inv, lt_div_iff₀ (by positivity)]
      nlinarith
    have h1 : (1.579 : ℝ) < 1 + Real.tanh 1 ^ 2 := by nlinarith
    have hexp : Real.exp (0.389 : ℝ) < 1.579 := by
      have hb := Real.exp_bound (x := (0.389 : ℝ)) (n := 5) (by rw [abs_of_pos (by norm_num)]; norm_num) (by norm_num)
      have hs : ∑ m ∈ Finset.range 5, (0.389 : ℝ) ^ m / (m.factorial : ℝ) < 1.476 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      have hr : |(0.389 : ℝ)| ^ 5 * (((5 : ℕ).succ : ℝ) / ((5 : ℕ).factorial * (5 : ℕ) : ℝ)) < 0.001 := by
        rw [abs_of_pos (by norm_num)]; norm_num [Nat.factorial]
      linarith [(abs_le.mp hb).2]
    have hlog : (0.389 : ℝ) < Real.log (1 + Real.tanh 1 ^ 2) :=
      (Real.lt_log_iff_exp_lt (by linarith)).mpr (hexp.trans h1)
    simp only [gfn, ψ]; linarith
  have hmin_eq : c_tight ≤ min (gfn (1 / 2)) (gfn 1) := by
    rw [hg_half_eq]; exact le_min le_rfl hg_half_le_one
  exact hmin_eq.trans hmin_end

/-- Helper: `weakPairHam` is pairwise commuting, so `exp(-t H_N)` factorizes into `N` commuting
    two-qubit factors `cosh(t η / N) I - sinh(t η / N) X_{L_j} X_{R_j}`. -/
lemma pairXX_comm (N : ℕ) (i j : Fin N) : pairXX N i * pairXX N j = pairXX N j * pairXX N i := by
  have h1 : ∀ a b : Fin N,
      Matrix.of (fun r s : Qubits N => if ∀ k ≠ a, r k = s k then pauliX (r a) (s a) else 0) *
      Matrix.of (fun r s : Qubits N => if ∀ k ≠ b, r k = s k then pauliX (r b) (s b) else 0) =
      Matrix.of (fun r s : Qubits N => if ∀ k ≠ b, r k = s k then pauliX (r b) (s b) else 0) *
      Matrix.of (fun r s : Qubits N => if ∀ k ≠ a, r k = s k then pauliX (r a) (s a) else 0) := by
    intro a b
    by_cases hab : a = b
    · subst hab; rfl
    ext r s
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have hl : ∑ t : Qubits N,
        (if ∀ k ≠ a, r k = t k then pauliX (r a) (t a) else 0) *
        (if ∀ k ≠ b, t k = s k then pauliX (t b) (s b) else 0) =
        if ∀ k, k ≠ a → k ≠ b → r k = s k then pauliX (r a) (s a) * pauliX (r b) (s b) else 0 := by
      let t0 : Qubits N := Function.update r a (s a)
      rw [Finset.sum_eq_single t0]
      · have hta : ∀ k ≠ a, r k = t0 k := fun k hk => by simp [t0, Function.update_of_ne hk]
        have htb : (∀ k ≠ b, t0 k = s k) ↔ (∀ k, k ≠ a → k ≠ b → r k = s k) := by
          constructor
          · intro h k hka hkb; have := h k hkb; simpa [t0, Function.update_of_ne hka] using this
          · intro h k hkb
            by_cases hka : k = a
            · subst hka; simp [t0]
            · simp [t0, Function.update_of_ne hka, h k hka hkb]
        rw [if_pos hta]
        by_cases hc : ∀ k, k ≠ a → k ≠ b → r k = s k
        · rw [if_pos (htb.mpr hc), if_pos hc]; simp [t0, Function.update_of_ne (Ne.symm hab)]
        · rw [if_neg (mt htb.mp hc), if_neg hc, mul_zero]
      · intro t _ ht
        by_cases h1 : ∀ k ≠ a, r k = t k
        · have h2 : ¬∀ k ≠ b, t k = s k := by
            intro hall; apply ht; funext k
            by_cases hka : k = a
            · rw [hka]; simp [t0, hall a hab]
            · simp [t0, Function.update_of_ne hka, ← h1 k hka]
          simp [h1, h2]
        · simp [h1]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hr : ∑ t : Qubits N,
        (if ∀ k ≠ b, r k = t k then pauliX (r b) (t b) else 0) *
        (if ∀ k ≠ a, t k = s k then pauliX (t a) (s a) else 0) =
        if ∀ k, k ≠ b → k ≠ a → r k = s k then pauliX (r b) (s b) * pauliX (r a) (s a) else 0 := by
      let t0 : Qubits N := Function.update r b (s b)
      rw [Finset.sum_eq_single t0]
      · have htb : ∀ k ≠ b, r k = t0 k := fun k hk => by simp [t0, Function.update_of_ne hk]
        have hta : (∀ k ≠ a, t0 k = s k) ↔ (∀ k, k ≠ b → k ≠ a → r k = s k) := by
          constructor
          · intro h k hkb hka; have := h k hka; simpa [t0, Function.update_of_ne hkb] using this
          · intro h k hka
            by_cases hkb : k = b
            · subst hkb; simp [t0]
            · simp [t0, Function.update_of_ne hkb, h k hkb hka]
        rw [if_pos htb]
        by_cases hc : ∀ k, k ≠ b → k ≠ a → r k = s k
        · rw [if_pos (hta.mpr hc), if_pos hc]; simp [t0, Function.update_of_ne hab]
        · rw [if_neg (mt hta.mp hc), if_neg hc, mul_zero]
      · intro t _ ht
        by_cases h1 : ∀ k ≠ b, r k = t k
        · have h2 : ¬∀ k ≠ a, t k = s k := by
            intro hall; apply ht; funext k
            by_cases hkb : k = b
            · rw [hkb]; simp [t0, hall b (Ne.symm hab)]
            · simp [t0, Function.update_of_ne hkb, ← h1 k hkb]
          simp [h1, h2]
        · simp [h1]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [hl, hr]
    have hiff : (∀ k, k ≠ a → k ≠ b → r k = s k) ↔ (∀ k, k ≠ b → k ≠ a → r k = s k) :=
      ⟨fun h k h1 h2 => h k h2 h1, fun h k h1 h2 => h k h2 h1⟩
    by_cases hc : ∀ k, k ≠ a → k ≠ b → r k = s k
    · rw [if_pos hc, if_pos (hiff.mp hc), mul_comm]
    · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
  unfold pairXX
  change (Matrix.of (fun r s : Qubits N => if ∀ k ≠ i, r k = s k then pauliX (r i) (s i) else 0) ⊗ₖ
          Matrix.of (fun r s : Qubits N => if ∀ k ≠ i, r k = s k then pauliX (r i) (s i) else 0)) *
         (Matrix.of (fun r s : Qubits N => if ∀ k ≠ j, r k = s k then pauliX (r j) (s j) else 0) ⊗ₖ
          Matrix.of (fun r s : Qubits N => if ∀ k ≠ j, r k = s k then pauliX (r j) (s j) else 0)) =
         (Matrix.of (fun r s : Qubits N => if ∀ k ≠ j, r k = s k then pauliX (r j) (s j) else 0) ⊗ₖ
          Matrix.of (fun r s : Qubits N => if ∀ k ≠ j, r k = s k then pauliX (r j) (s j) else 0)) *
         (Matrix.of (fun r s : Qubits N => if ∀ k ≠ i, r k = s k then pauliX (r i) (s i) else 0) ⊗ₖ
          Matrix.of (fun r s : Qubits N => if ∀ k ≠ i, r k = s k then pauliX (r i) (s i) else 0))
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h1 i j]

set_option maxHeartbeats 400000 in
lemma pairXX_sq (N : ℕ) (j : Fin N) : pairXX N j * pairXX N j = 1 := by
  have hpx_flip : ∀ x : Fin 2, pauliX x (if x = 0 then 1 else 0) * pauliX (if x = 0 then 1 else 0) x = 1 :=
    fun x => by fin_cases x <;> simp [pauliX]
  have hpx_diag : ∀ x : Fin 2, pauliX x x = 0 :=
    fun x => by fin_cases x <;> simp [pauliX]
  have hpx_ne : ∀ x y : Fin 2, y ≠ (if x = 0 then 1 else 0) → y = x := by
    intro x y h; fin_cases x <;> fin_cases y <;> first | rfl | exact absurd rfl h
  have hpx_off : ∀ x y z : Fin 2, x ≠ z → pauliX x y * pauliX y z = 0 := by
    intro x y z h
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      first | exact absurd rfl h | simp [pauliX]
  have h1 : Matrix.of (fun r s : Qubits N => if ∀ k ≠ j, r k = s k then pauliX (r j) (s j) else 0) *
      Matrix.of (fun r s : Qubits N => if ∀ k ≠ j, r k = s k then pauliX (r j) (s j) else 0) = 1 := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hrs : r = s
    · subst hrs
      rw [if_pos rfl, Finset.sum_eq_single (Function.update r j (if r j = 0 then 1 else 0))]
      · have hne : ∀ k ≠ j, r k = Function.update r j (if r j = 0 then 1 else 0) k :=
          fun k hk => (Function.update_of_ne hk _ _).symm
        have hne' : ∀ k ≠ j, Function.update r j (if r j = 0 then 1 else 0) k = r k :=
          fun k hk => Function.update_of_ne hk _ _
        rw [if_pos hne, if_pos hne', Function.update_self]
        exact hpx_flip (r j)
      · intro t _ ht
        by_cases h1 : ∀ k ≠ j, r k = t k
        · have htj : t j ≠ (if r j = 0 then 1 else 0) := by
            intro he; apply ht; funext k
            by_cases hk : k = j
            · rw [hk, Function.update_self]; exact he
            · rw [Function.update_of_ne hk, ← h1 k hk]
          have htr : t j = r j := hpx_ne (r j) (t j) htj
          rw [if_pos h1, htr, hpx_diag (r j), zero_mul]
        · rw [if_neg h1, zero_mul]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · rw [if_neg hrs]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases h1 : ∀ k ≠ j, r k = t k
      · by_cases h2 : ∀ k ≠ j, t k = s k
        · have hne : r j ≠ s j := by
            intro he; apply hrs; funext k
            by_cases hk : k = j
            · rwa [hk]
            · exact (h1 k hk).trans (h2 k hk)
          rw [if_pos h1, if_pos h2]
          exact hpx_off (r j) (t j) (s j) hne
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  unfold pairXX
  change (Matrix.of (fun r s : Qubits N => if ∀ k ≠ j, r k = s k then pauliX (r j) (s j) else 0) ⊗ₖ
          Matrix.of (fun r s : Qubits N => if ∀ k ≠ j, r k = s k then pauliX (r j) (s j) else 0)) *
         (Matrix.of (fun r s : Qubits N => if ∀ k ≠ j, r k = s k then pauliX (r j) (s j) else 0) ⊗ₖ
          Matrix.of (fun r s : Qubits N => if ∀ k ≠ j, r k = s k then pauliX (r j) (s j) else 0)) = 1
  rw [← Matrix.mul_kronecker_mul, h1, Matrix.one_kronecker_one]

/-- Single-pair Boltzmann operator `e^{-x · X_{L_j} X_{R_j}} = cosh x · I - sinh x · X_{L_j} X_{R_j}`. -/
lemma boltzmannOp_pairXX (N : ℕ) (j : Fin N) (x : ℝ) :
    NormedSpace.exp ℂ ((-x : ℂ) • pairXX N j) =
      (Real.cosh x : ℂ) • (1 : Matrix (Qubits N × Qubits N) (Qubits N × Qubits N) ℂ) -
        (Real.sinh x : ℂ) • pairXX N j := by
  let P := pairXX N j
  let Pp : Matrix (Qubits N × Qubits N) (Qubits N × Qubits N) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 + P)
  let Pm : Matrix (Qubits N × Qubits N) (Qubits N × Qubits N) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 - P)
  have hPP : P * P = 1 := pairXX_sq N j
  have hsum : Pp + Pm = 1 := by
    ext a b; simp only [Pp, Pm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  have hsub : Pp - Pm = P := by
    ext a b; simp only [Pp, Pm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  have hpp : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul,
      Matrix.mul_one, hPP, smul_smul]
    ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  have hmm : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, Matrix.one_mul,
      Matrix.mul_one, hPP, smul_smul]
    ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  have hpm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub, Matrix.one_mul,
      Matrix.mul_one, hPP, smul_smul]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul]; push_cast; ring
  have hmp : Pm * Pp = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_add, Matrix.one_mul,
      Matrix.mul_one, hPP, smul_smul]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul]; push_cast; ring
  have hpow : ∀ n : ℕ, ((-x : ℂ) • (Pp - Pm)) ^ n = ((-x : ℂ) ^ n) • Pp + ((x : ℂ) ^ n) • Pm := by
    intro n
    induction n with
    | zero => simp [hsum]
    | succ n ih =>
      have hL : (Pp - Pm) * Pp = Pp := by rw [sub_mul, hpp, hmp, sub_zero]
      have hR : (Pp - Pm) * Pm = -Pm := by rw [sub_mul, hpm, hmm, zero_sub]
      rw [pow_succ', ih, Matrix.smul_mul, mul_add,
        Matrix.mul_smul (Pp - Pm) ((-x : ℂ) ^ n) Pp,
        Matrix.mul_smul (Pp - Pm) ((x : ℂ) ^ n) Pm, hL, hR]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, pow_succ']
      ring
  letI : SeminormedRing (Matrix (Qubits N × Qubits N) (Qubits N × Qubits N) ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix (Qubits N × Qubits N) (Qubits N × Qubits N) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Qubits N × Qubits N) (Qubits N × Qubits N) ℂ) := Matrix.linftyOpNormedAlgebra
  have hser := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-x : ℂ) • P)
  have hs1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-x : ℂ)).smul_const Pp
  have hs2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (x : ℂ)).smul_const Pm
  have hcomb : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • ((-x : ℂ) • P) ^ n)
      (NormedSpace.exp ℂ (-x : ℂ) • Pp + NormedSpace.exp ℂ (x : ℂ) • Pm) := by
    refine (hs1.add hs2).congr_fun fun n => ?_
    have hn : ((-x : ℂ) • P) ^ n = ((-x : ℂ) ^ n) • Pp + ((x : ℂ) ^ n) • Pm := by
      rw [← hsub]; exact hpow n
    rw [hn, smul_add]
    simp only [smul_smul, smul_eq_mul]
  have huniq := hser.unique hcomb
  rw [huniq, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  simp only [Pp, Pm, smul_smul, Real.cosh_eq, Real.sinh_eq]
  ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]; push_cast; ring

set_option maxHeartbeats 400000 in
/-- Exact Rényi entropy formula for `weakPairOp N η` (`Eq. (10)` in the paper):
    `S_α(Ψ_β^{(N)}; L L̄) = (N / (1 - α)) · log (p_+(x_N)^α + p_-(x_N)^α)` with `x_N = β η / (2 N)`,
    `p_+(x) = cosh² x / cosh (2 x)`, `p_-(x) = sinh² x / cosh (2 x)`. -/
lemma weakPair_renyi_formula (N : ℕ) (_hN : 1 ≤ N) {η β α : ℝ} (_hβ : 0 ≤ β) (_hη : 0 < η)
    (hα : 0 < α) (hα1 : α ≠ 1) :
    let x := β * η / (2 * (N : ℝ))
    let pPlus := Real.cosh x ^ 2 / Real.cosh (2 * x)
    let pMinus := Real.sinh x ^ 2 / Real.cosh (2 * x)
    purifiedRenyi (weakPairOp N η) β α =
      (N : ℝ) / (1 - α) * Real.log (pPlus ^ α + pMinus ^ α) := by
  intro x pPlus pMinus
  -- Expand `A_β = ∏_j (cosh x · I - sinh x · X_{L_j} X_{R_j}) = ∑_{s : Fin N → Bool} c_s · X_L^s ⊗ₖ X_R^s`!
  -- Because `{2^{-N/2} X^s}` is Hilbert–Schmidt orthonormal on `Qubits N`, the operator-Schmidt
  -- coefficients are literally `s_b = 2^N · cosh(x)^{N - |b|} · |sinh(x)|^{|b|}`!
  let XL : (Fin N → Bool) → Matrix (Qubits N) (Qubits N) ℂ := fun b => Matrix.of fun r s =>
    ∏ k : Fin N, if b k then pauliX (r k) (s k) else (if r k = s k then 1 else 0)
  have hXL_eq : ∀ b r s, XL b r s = ∏ k : Fin N,
      if b k then pauliX (r k) (s k) else (if r k = s k then 1 else 0) := fun _ _ _ => rfl
  have hXL_orthonorm : ∀ b₁ b₂ : Fin N → Bool,
      ((XL b₁)ᴴ * XL b₂).trace = if b₁ = b₂ then (2 ^ N : ℂ) else 0 := by
    intro b₁ b₂
    have htr : ((XL b₁)ᴴ * XL b₂).trace =
        ∏ k : Fin N, ∑ i : Fin 2, ∑ j : Fin 2,
          star (if b₁ k then pauliX j i else if j = i then 1 else 0) *
          (if b₂ k then pauliX j i else if j = i then 1 else 0) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hXL_eq]
      simp_rw [star_prod, ← Finset.prod_mul_distrib]
      -- Swap outer product of sums with sum over `Qubits N × Qubits N`.
      have hre : (∑ i : Qubits N, ∑ j : Qubits N, ∏ k : Fin N,
          star (if b₁ k then pauliX (j k) (i k) else if j k = i k then 1 else 0) *
          (if b₂ k then pauliX (j k) (i k) else if j k = i k then 1 else 0)) =
          ∑ p : Fin N → Fin 2 × Fin 2, ∏ k : Fin N,
            star (if b₁ k then pauliX (p k).2 (p k).1 else if (p k).2 = (p k).1 then 1 else 0) *
            (if b₂ k then pauliX (p k).2 (p k).1 else if (p k).2 = (p k).1 then 1 else 0) := by
        let e : (Qubits N × Qubits N) ≃ (Fin N → Fin 2 × Fin 2) := Equiv.arrowProdEquivProdArrow (Fin 2) (Fin 2) (Fin N) |>.symm
        rw [← Fintype.sum_prod_type']
        exact e.sum_comp (fun p => ∏ k : Fin N,
          star (if b₁ k then pauliX (p k).2 (p k).1 else if (p k).2 = (p k).1 then 1 else 0) *
          (if b₂ k then pauliX (p k).2 (p k).1 else if (p k).2 = (p k).1 then 1 else 0))
      rw [hre]
      refine (Fintype.prod_sum (fun (k : Fin N) (q : Fin 2 × Fin 2) =>
        star (if b₁ k = true then pauliX q.2 q.1 else if q.2 = q.1 then (1 : ℂ) else 0) *
        (if b₂ k = true then pauliX q.2 q.1 else if q.2 = q.1 then 1 else 0))).symm.trans ?_
      refine Finset.prod_congr rfl fun k _ => ?_
      exact Fintype.sum_prod_type _
    rw [htr]
    by_cases h : b₁ = b₂
    · subst h; simp only [if_true]
      calc ∏ k : Fin N, ∑ i : Fin 2, ∑ j : Fin 2, _
          = ∏ _k : Fin N, (2 : ℂ) := Finset.prod_congr rfl fun k _ => by
              cases b₁ k <;> (simp [Fin.sum_univ_two, pauliX]; try norm_num)
        _ = (2 ^ N : ℂ) := by simp [Finset.prod_const]
    · rw [if_neg h]
      obtain ⟨k, hk⟩ : ∃ k, b₁ k ≠ b₂ k := by
        by_contra hh; push_neg at hh; exact h (funext hh)
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      cases hb1 : b₁ k <;> cases hb2 : b₂ k <;> simp_all [Fin.sum_univ_two, pauliX]
  -- Exact coefficients `coeff b = ∏_k (if b k then -sinh x else cosh x)`.
  let coeff : (Fin N → Bool) → ℝ := fun b =>
    ∏ k : Fin N, if b k then -Real.sinh x else Real.cosh x
  have hA_eq : A_beta (weakPairOp N η) β = ∑ b : Fin N → Bool, (coeff b : ℂ) • (XL b ⊗ₖ XL b) := by
    unfold A_beta weakPairOp boltzmannOp
    have harg : (-(β / 2 : ℝ) : ℂ) • (((η / (N : ℝ) : ℝ) : ℂ) • ∑ j : Fin N, pairXX N j) =
        ∑ j : Fin N, ((-x : ℂ) • pairXX N j) := by
      rw [smul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; simp [x]; ring
    rw [harg]
    have hfin_exp : ∀ s : Finset (Fin N),
        NormedSpace.exp ℂ (∑ j ∈ s, ((-x : ℂ) • pairXX N j)) =
          ∑ b ∈ s.powerset,
            ((∏ j ∈ s, if j ∈ b then -Real.sinh x else Real.cosh x : ℝ) : ℂ) •
            ((Matrix.of fun r t : Qubits N => ∏ k : Fin N, if k ∈ b then pauliX (r k) (t k) else if r k = t k then 1 else 0) ⊗ₖ
             (Matrix.of fun r t : Qubits N => ∏ k : Fin N, if k ∈ b then pauliX (r k) (t k) else if r k = t k then 1 else 0)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.powerset_empty,
          Finset.sum_singleton, Finset.prod_empty, Complex.ofReal_one, one_smul]
        ext ⟨aL, aR⟩ ⟨bL, bR⟩
        simp only [Matrix.one_apply, Matrix.kroneckerMap_apply, Finset.not_mem_empty,
          if_false, Prod.ext_iff, Matrix.of_apply]
        by_cases hL : aL = bL <;> by_cases hR : aR = bR
        · subst hL hR; simp
        · have : ∃ k, aR k ≠ bR k := by by_contra hh; push_neg at hh; exact hR (funext hh)
          obtain ⟨k, hk⟩ := this
          simp only [hL, hR, and_false, if_false]
          have : (∏ k : Fin N, if aR k = bR k then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
          rw [this, mul_zero]
        · have : ∃ k, aL k ≠ bL k := by by_contra hh; push_neg at hh; exact hL (funext hh)
          obtain ⟨k, hk⟩ := this
          simp only [hL, hR, false_and, if_false]
          have : (∏ k : Fin N, if aL k = bL k then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
          rw [this, zero_mul]
        · have : ∃ k, aL k ≠ bL k := by by_contra hh; push_neg at hh; exact hL (funext hh)
          obtain ⟨k, hk⟩ := this
          simp only [hL, hR, and_self, if_false]
          have : (∏ k : Fin N, if aL k = bL k then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
          rw [this, zero_mul]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hcomm : Commute ((-x : ℂ) • pairXX N a) (∑ j ∈ s, ((-x : ℂ) • pairXX N j)) :=
          Commute.sum_right _ _ _ fun j _ =>
            (Commute.smul_left (Commute.smul_right (pairXX_comm N a j) _) _)
        rw [exp_add_of_commute_matrix hcomm, boltzmannOp_pairXX, ih]
        -- Helper: multiplying by `pairXX N a` toggles membership of `a` in `b` (when `a ∉ b`).
        have hmul_pair : ∀ (b : Finset (Fin N)), a ∉ b →
            pairXX N a *
              ((Matrix.of fun r t : Qubits N => ∏ k : Fin N, if k ∈ b then pauliX (r k) (t k) else if r k = t k then 1 else 0) ⊗ₖ
               (Matrix.of fun r t : Qubits N => ∏ k : Fin N, if k ∈ b then pauliX (r k) (t k) else if r k = t k then 1 else 0)) =
            ((Matrix.of fun r t : Qubits N => ∏ k : Fin N, if k ∈ insert a b then pauliX (r k) (t k) else if r k = t k then 1 else 0) ⊗ₖ
             (Matrix.of fun r t : Qubits N => ∏ k : Fin N, if k ∈ insert a b then pauliX (r k) (t k) else if r k = t k then 1 else 0)) := by
          intro b hab
          have h1 : Matrix.of (fun r t : Qubits N => if ∀ k ≠ a, r k = t k then pauliX (r a) (t a) else 0) *
              Matrix.of (fun r t : Qubits N => ∏ k : Fin N, if k ∈ b then pauliX (r k) (t k) else if r k = t k then 1 else 0) =
              Matrix.of (fun r t : Qubits N => ∏ k : Fin N, if k ∈ insert a b then pauliX (r k) (t k) else if r k = t k then 1 else 0) := by
            ext r t
            simp only [Matrix.mul_apply, Matrix.of_apply]
            rw [Finset.sum_eq_single (Function.update r a (t a))]
            · have hcond : ∀ k ≠ a, r k = Function.update r a (t a) k := fun k hk => by simp [Function.update_of_ne hk]
              rw [if_pos hcond, Function.update_self]
              rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
              rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
              simp only [hab, if_false, Function.update_self, Finset.mem_insert_self, if_true]
              have hrest : (∏ k ∈ Finset.univ.erase a,
                  if k ∈ b then pauliX (Function.update r a (t a) k) (t k)
                  else if Function.update r a (t a) k = t k then 1 else 0) =
                  (∏ k ∈ Finset.univ.erase a,
                  if k ∈ insert a b then pauliX (r k) (t k)
                  else if r k = t k then 1 else 0) := by
                refine Finset.prod_congr rfl fun k hk => ?_
                have hka : k ≠ a := (Finset.mem_erase.mp hk).1
                simp [Function.update_of_ne hka, hka]
              rw [hrest, mul_one]; ring
            · intro u _ hu
              by_cases hcond : ∀ k ≠ a, r k = u k
              · have hua : u a ≠ t a := fun he => hu (funext fun k =>
                  if hk : k = a then by rw [hk, Function.update_self]; exact he
                  else by rw [Function.update_of_ne hk, ← hcond k hk])
                have hz : (∏ k : Fin N, if k ∈ b then pauliX (u k) (t k) else if u k = t k then 1 else 0) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ a) (by simp [hab, hua])
                rw [hz, mul_zero]
              · rw [if_neg hcond, zero_mul]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          change (Matrix.of (fun r t : Qubits N => if ∀ k ≠ a, r k = t k then pauliX (r a) (t a) else 0) ⊗ₖ
                  Matrix.of (fun r t : Qubits N => if ∀ k ≠ a, r k = t k then pauliX (r a) (t a) else 0)) * _ = _
          rw [← Matrix.mul_kronecker_mul, h1]
        rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sum,
          Finset.smul_sum, Finset.smul_sum, Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.sum_image (by
            intro b₁ hb₁ b₂ hb₂ he
            have ha1 : a ∉ b₁ := fun h => ha (Finset.mem_powerset.mp hb₁ h)
            have ha2 : a ∉ b₂ := fun h => ha (Finset.mem_powerset.mp hb₂ h)
            have := congrArg (fun t => t.erase a) he
            simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this)]
          rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun b hb => ?_
            have hab : a ∉ b := fun h => ha (Finset.mem_powerset.mp hb h)
            rw [smul_smul, Finset.prod_insert ha, if_neg hab]
            congr 1; push_cast; ring
          · refine Finset.sum_congr rfl fun b hb => ?_
            have hab : a ∉ b := fun h => ha (Finset.mem_powerset.mp hb h)
            rw [Matrix.mul_smul, smul_smul, hmul_pair b hab, Finset.prod_insert ha, if_pos (Finset.mem_insert_self a b)]
            have hprod_eq : (∏ j ∈ s, if j ∈ insert a b then -Real.sinh x else Real.cosh x) =
                ∏ j ∈ s, if j ∈ b then -Real.sinh x else Real.cosh x :=
              Finset.prod_congr rfl fun j hj => by simp [show j ≠ a from fun he => ha (he ▸ hj)]
            rw [hprod_eq, ← neg_smul]
            congr 1; push_cast; ring
        · rw [Finset.disjoint_left]; intro b hb1 hb2
          obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hb2
          exact ha (Finset.mem_powerset.mp hb1 (Finset.mem_insert_self a b'))
    have hres := hfin_exp Finset.univ
    rw [hres]
    let eB : Finset (Fin N) ≃ (Fin N → Bool) :=
      { toFun := fun s k => decide (k ∈ s)
        invFun := fun b => Finset.univ.filter fun k => b k = true
        left_inv := fun s => by ext k; simp
        right_inv := fun b => by funext k; by_cases h : b k = true <;> simp [h] }
    rw [show (Finset.univ : Finset (Fin N)).powerset = Finset.univ by ext s; simp]
    refine (Finset.sum_congr rfl fun s _ => ?_).trans
      (eB.sum_comp (fun b => (coeff b : ℂ) • (XL b ⊗ₖ XL b)))
    have hc_eq : coeff (eB s) = ∏ j : Fin N, if j ∈ s then -Real.sinh x else Real.cosh x :=
      Finset.prod_congr rfl fun k _ => by by_cases hk : k ∈ s <;> simp [eB, hk]
    have hX_eq : XL (eB s) = Matrix.of fun r t : Qubits N =>
        ∏ k : Fin N, if k ∈ s then pauliX (r k) (t k) else if r k = t k then 1 else 0 := by
      ext r t; rw [hXL_eq, Matrix.of_apply]
      exact Finset.prod_congr rfl fun k _ => by by_cases hk : k ∈ s <;> simp [eB, hk]
    rw [hc_eq, hX_eq]
  -- Now compute `purifiedMarginalLL`: its eigenvalues are literally `(2^N * coeff b)^2 / Z_β`!
  have hZ_eq : Z_beta (weakPairOp N η) β = (4 * Real.cosh (2 * x)) ^ N := by
    rw [← hsNorm_A_beta_sq (by
      unfold weakPairOp
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
      simp only [Complex.star_def, Complex.conj_ofReal]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      ext ⟨aL, aR⟩ ⟨bL, bR⟩
      simp only [pairXX, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, StarMul.star_mul]
      have hX : ∀ p q : Fin N → Fin 2,
          star (if ∀ k ≠ j, q k = p k then pauliX (q j) (p j) else 0) =
          if ∀ k ≠ j, p k = q k then pauliX (p j) (q j) else 0 := fun p q => by
        by_cases h : ∀ k ≠ j, p k = q k
        · rw [if_pos (fun k hk => (h k hk).symm), if_pos h]
          exact congrArg (fun M : Matrix _ _ ℂ => M (p j) (q j)) pauliX_isHermitian.eq
        · rw [if_neg (fun h' => h fun k hk => (h' k hk).symm), if_neg h, star_zero]
      change star (if ∀ k ≠ j, bR k = aR k then pauliX (bR j) (aR j) else 0) *
             star (if ∀ k ≠ j, bL k = aL k then pauliX (bL j) (aL j) else 0) = _
      rw [hX aR bR, hX aL bL, mul_comm]) β]
    rw [hA_eq]
    have hsq : hsNorm (∑ b : Fin N → Bool, (coeff b : ℂ) • (XL b ⊗ₖ XL b)) ^ 2 =
        ∑ b : Fin N → Bool, (coeff b) ^ 2 * (4 : ℝ) ^ N := by
      rw [hsNorm_sq_eq_trace_re, Matrix.conjTranspose_sum, Matrix.sum_mul]
      simp_rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          conjTranspose_kronecker', ← Matrix.mul_kronecker_mul, Matrix.trace_smul,
          Matrix.trace_kronecker, hXL_orthonorm b₁ b₁, if_true, smul_eq_mul,
          Complex.star_def, Complex.conj_ofReal]
        have : ((coeff b₁ : ℂ) * (coeff b₁ : ℂ) * ((2 ^ N : ℂ) * (2 ^ N : ℂ))) =
            (((coeff b₁) ^ 2 * (4 : ℝ) ^ N : ℝ) : ℂ) := by
          push_cast; rw [show (4 : ℂ) = 2 * 2 by norm_num, mul_pow]; ring
        rw [this, Complex.ofReal_re]
      · intro b₂ _ hb2
        simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
          conjTranspose_kronecker', ← Matrix.mul_kronecker_mul, Matrix.trace_smul,
          Matrix.trace_kronecker, hXL_orthonorm b₁ b₂, if_neg (Ne.symm hb2),
          mul_zero, zero_mul, smul_zero, Complex.zero_re]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [hsq, ← Finset.sum_mul]
    have hsum_coeff : ∑ b : Fin N → Bool, (coeff b) ^ 2 = (Real.cosh (2 * x)) ^ N := by
      have : ∀ b : Fin N → Bool, (coeff b) ^ 2 =
          ∏ k : Fin N, if b k then Real.sinh x ^ 2 else Real.cosh x ^ 2 := fun b => by
        simp only [coeff, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun k _ => by cases b k <;> simp
      simp_rw [this]
      rw [show (∑ b : Fin N → Bool, ∏ k : Fin N, if b k = true then Real.sinh x ^ 2 else Real.cosh x ^ 2) =
          ∏ _k : Fin N, ∑ c : Bool, (if c = true then Real.sinh x ^ 2 else Real.cosh x ^ 2) from
        (Fintype.prod_sum (fun (_ : Fin N) (c : Bool) => if c = true then Real.sinh x ^ 2 else Real.cosh x ^ 2)).symm]
      calc ∏ _k : Fin N, ∑ c : Bool, (if c = true then Real.sinh x ^ 2 else Real.cosh x ^ 2)
          = ∏ _k : Fin N, (Real.cosh x ^ 2 + Real.sinh x ^ 2) :=
              Finset.prod_congr rfl fun _ _ => by simp [Fintype.sum_bool]; ring
        _ = (Real.cosh (2 * x)) ^ N := by
              have hch : Real.cosh x ^ 2 + Real.sinh x ^ 2 = Real.cosh (2 * x) := by
                rw [Real.cosh_eq, Real.sinh_eq, Real.cosh_eq]
                have he1 : Real.exp x * Real.exp x = Real.exp (2 * x) := by rw [← Real.exp_add]; congr 1; ring
                have he2 : Real.exp (-x) * Real.exp (-x) = Real.exp (-(2 * x)) := by rw [← Real.exp_add]; congr 1; ring
                have he3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
                nlinarith
              rw [hch, Finset.prod_const, Finset.card_fin]
    rw [hsum_coeff, ← mul_pow, mul_comm]
  -- Exact sum of `p_b^α` equals `(pPlus^α + pMinus^α)^N`!
  have hprob_sum : ∑ b : Fin N → Bool, ((4 : ℝ) ^ N * (coeff b) ^ 2 / Z_beta (weakPairOp N η) β) ^ α =
      (pPlus ^ α + pMinus ^ α) ^ N := by
    rw [hZ_eq]
    have hterm : ∀ b : Fin N → Bool,
        ((4 : ℝ) ^ N * (coeff b) ^ 2 / (4 * Real.cosh (2 * x)) ^ N) ^ α =
        ∏ k : Fin N, if b k then pMinus ^ α else pPlus ^ α := fun b => by
      have hdiv : (4 : ℝ) ^ N * (coeff b) ^ 2 / (4 * Real.cosh (2 * x)) ^ N =
          ∏ k : Fin N, if b k then pMinus else pPlus := by
        rw [mul_pow, mul_div_mul_left _ _ (by positivity : (4 : ℝ) ^ N ≠ 0)]
        rw [show (coeff b) ^ 2 = ∏ k : Fin N, if b k then Real.sinh x ^ 2 else Real.cosh x ^ 2 by
          simp only [coeff, ← Finset.prod_pow]; exact Finset.prod_congr rfl fun k _ => by cases b k <;> simp]
        rw [show Real.cosh (2 * x) ^ N = ∏ _k : Fin N, Real.cosh (2 * x) by simp [Finset.prod_const],
            ← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun k _ => by cases b k <;> simp [pPlus, pMinus]
      rw [hdiv]
      rw [← Real.finset_prod_rpow _ _ fun k _ => by cases b k <;> positivity]
      exact Finset.prod_congr rfl fun k _ => by cases b k <;> simp
    simp_rw [hterm]
    rw [show (∑ b : Fin N → Bool, ∏ k : Fin N, if b k = true then pMinus ^ α else pPlus ^ α) =
        ∏ _k : Fin N, ∑ c : Bool, (if c = true then pMinus ^ α else pPlus ^ α) from
      (Fintype.prod_sum (fun (_ : Fin N) (c : Bool) => if c = true then pMinus ^ α else pPlus ^ α)).symm]
    calc ∏ _k : Fin N, ∑ c : Bool, (if c = true then pMinus ^ α else pPlus ^ α)
        = ∏ _k : Fin N, (pPlus ^ α + pMinus ^ α) :=
            Finset.prod_congr rfl fun _ _ => by simp [Fintype.sum_bool]; ring
      _ = (pPlus ^ α + pMinus ^ α) ^ N := by simp [Finset.prod_const]
  -- Extend `{I, X}^{⊗ N}` to the full `4^N`-element Hilbert–Schmidt orthogonal basis `{I, X, Z, XZ}^{⊗ N}`
  -- so the unitary diagonalizing `purifiedMarginalLL` is square on `Qubits N × Qubits N`.
  let pauli4 : Bool × Bool → Fin 2 → Fin 2 → ℂ := fun p i j =>
    match p with
    | (false, false) => if i = j then 1 else 0
    | (true, false)  => pauliX i j
    | (false, true)  => if i = j then (if i = 0 then 1 else -1) else 0
    | (true, true)   => (if j = 0 then 1 else -1) * pauliX i j
  have hpauli4_ortho : ∀ p₁ p₂ : Bool × Bool,
      ∑ i : Fin 2, ∑ j : Fin 2, star (pauli4 p₁ j i) * pauli4 p₂ j i =
        if p₁ = p₂ then 2 else 0 := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
      simp [pauli4, pauliX, Fin.sum_univ_two] <;> norm_num
  let XL4 : (Fin N → Bool × Bool) → Matrix (Qubits N) (Qubits N) ℂ := fun c =>
    Matrix.of fun r s => ∏ k : Fin N, pauli4 (c k) (r k) (s k)
  have hXL4_orthonorm : ∀ c₁ c₂ : Fin N → Bool × Bool,
      ((XL4 c₁)ᴴ * XL4 c₂).trace = if c₁ = c₂ then (2 ^ N : ℂ) else 0 := by
    intro c₁ c₂
    have htr : ((XL4 c₁)ᴴ * XL4 c₂).trace =
        ∏ k : Fin N, ∑ i : Fin 2, ∑ j : Fin 2,
          star (pauli4 (c₁ k) j i) * pauli4 (c₂ k) j i := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        XL4, Matrix.of_apply]
      simp_rw [star_prod, ← Finset.prod_mul_distrib]
      have hre : (∑ i : Qubits N, ∑ j : Qubits N, ∏ k : Fin N,
          star (pauli4 (c₁ k) (j k) (i k)) * pauli4 (c₂ k) (j k) (i k)) =
          ∑ p : Fin N → Fin 2 × Fin 2, ∏ k : Fin N,
            star (pauli4 (c₁ k) (p k).2 (p k).1) * pauli4 (c₂ k) (p k).2 (p k).1 := by
        let e : (Qubits N × Qubits N) ≃ (Fin N → Fin 2 × Fin 2) :=
          Equiv.arrowProdEquivProdArrow (Fin 2) (Fin 2) (Fin N) |>.symm
        rw [← Fintype.sum_prod_type']
        exact e.sum_comp (fun p => ∏ k : Fin N,
          star (pauli4 (c₁ k) (p k).2 (p k).1) * pauli4 (c₂ k) (p k).2 (p k).1)
      rw [hre]
      refine (Fintype.prod_sum (fun (k : Fin N) (q : Fin 2 × Fin 2) =>
        star (pauli4 (c₁ k) q.2 q.1) * pauli4 (c₂ k) q.2 q.1)).symm.trans ?_
      refine Finset.prod_congr rfl fun k _ => Fintype.sum_prod_type _
    rw [htr]
    by_cases h : c₁ = c₂
    · subst h; simp only [if_true]
      calc ∏ k : Fin N, ∑ i : Fin 2, ∑ j : Fin 2, _
          = ∏ _k : Fin N, (2 : ℂ) := Finset.prod_congr rfl fun k _ => by
              simpa using hpauli4_ortho (c₁ k) (c₁ k)
        _ = (2 ^ N : ℂ) := by simp [Finset.prod_const]
    · rw [if_neg h]
      obtain ⟨k, hk⟩ : ∃ k, c₁ k ≠ c₂ k := by
        by_contra hh; push_neg at hh; exact h (funext hh)
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simpa [hk] using hpauli4_ortho (c₁ k) (c₂ k)
  let emb : (Fin N → Bool) → (Fin N → Bool × Bool) := fun b k => (b k, false)
  have hemb_inj : Function.Injective emb :=
    fun _ _ h => funext fun k => congrArg Prod.fst (congrFun h k)
  have hXL4_emb : ∀ b : Fin N → Bool, XL4 (emb b) = XL b := by
    intro b; ext r s
    simp only [XL4, Matrix.of_apply, hXL_eq, emb]
    refine Finset.prod_congr rfl fun k _ => by cases b k <;> simp [pauli4]
  let coeff4 : (Fin N → Bool × Bool) → ℝ := fun c =>
    if ∀ k, (c k).2 = false then coeff (fun k => (c k).1) else 0
  have hA_eq4 : A_beta (weakPairOp N η) β =
      ∑ c : Fin N → Bool × Bool, (coeff4 c : ℂ) • (XL4 c ⊗ₖ XL4 c) := by
    rw [hA_eq]
    have hsub : ∑ c ∈ Finset.univ.image emb, (coeff4 c : ℂ) • (XL4 c ⊗ₖ XL4 c) =
        ∑ c : Fin N → Bool × Bool, (coeff4 c : ℂ) • (XL4 c ⊗ₖ XL4 c) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
      have hnot : ¬ ∀ k : Fin N, (c k).2 = false := fun hall =>
        hc (Finset.mem_image.mpr ⟨fun k => (c k).1, Finset.mem_univ _,
          funext fun k => Prod.ext rfl (hall k).symm⟩)
      simp [coeff4, if_neg hnot]
    rw [← hsub, Finset.sum_image (fun b1 _ b2 _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [coeff4, emb, hXL4_emb]
  let M4 : (Fin N → Bool × Bool) → Matrix (Qubits N × Qubits N) (Qubits N × Qubits N) ℂ :=
    fun c => Matrix.of fun r s => XL4 c r.1 r.2 * XL4 c s.1 s.2
  let v : (Fin N → Bool × Bool) → (Qubits N × Qubits N) → ℂ := fun c p =>
    ((Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℂ) * XL4 c p.1 p.2
  have hv_ortho : ∀ c₁ c₂ : Fin N → Bool × Bool,
      ∑ p : Qubits N × Qubits N, star (v c₁ p) * v c₂ p = if c₁ = c₂ then 1 else 0 := by
    intro c₁ c₂
    simp only [v, StarMul.star_mul]
    have hsc : ((Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℂ) =
        ((2 : ℂ) ^ N)⁻¹ := by
      have hr : (Real.sqrt ((2 : ℝ) ^ N))⁻¹ * (Real.sqrt ((2 : ℝ) ^ N))⁻¹ = ((2 : ℝ) ^ N)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      have hcast : (((Real.sqrt ((2 : ℝ) ^ N))⁻¹ * (Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℝ) : ℂ) =
          ((((2 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) := congrArg (fun r : ℝ => (r : ℂ)) hr
      simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
        Complex.ofReal_ofNat] using hcast
    calc ∑ p : Qubits N × Qubits N,
            (star (XL4 c₁ p.1 p.2) * star ((Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℂ)) *
            (((Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℂ) * XL4 c₂ p.1 p.2)
        = (((2 : ℂ) ^ N)⁻¹) * ∑ p : Qubits N × Qubits N,
            (starRingEnd ℂ) (XL4 c₁ p.1 p.2) * XL4 c₂ p.1 p.2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by
              rw [Complex.star_def, show (starRingEnd ℂ) ((Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℂ) =
                ((Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℂ) from by
                exact_mod_cast Complex.conj_ofReal ((Real.sqrt ((2 : ℝ) ^ N))⁻¹), ← hsc]; ring
      _ = (((2 : ℂ) ^ N)⁻¹) * ((XL4 c₁)ᴴ * XL4 c₂).trace := by
            congr 1
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = if c₁ = c₂ then 1 else 0 := by
            rw [hXL4_orthonorm]
            by_cases h12 : c₁ = c₂
            · rw [if_pos h12, if_pos h12]
              exact inv_mul_cancel₀ (pow_ne_zero N two_ne_zero)
            · rw [if_neg h12, if_neg h12, mul_zero]
  -- Assemble the square unitary matrix `U` via `eQ : (Fin N → Bool × Bool) ≃ (Qubits N × Qubits N)`.
  obtain ⟨eQ⟩ : Nonempty ((Fin N → Bool × Bool) ≃ (Qubits N × Qubits N)) :=
    ⟨Fintype.equivOfCardEq (by
      simp only [Qubits, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool,
        Fintype.card_fin, Finset.prod_const, Finset.card_fin]
      exact mul_pow 2 2 N)⟩
  let U : Matrix (Qubits N × Qubits N) (Fin N → Bool × Bool) ℂ := Matrix.of fun p c => v c p
  have hUsU : Uᴴ * U = 1 := by
    ext c₁ c₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U, Matrix.of_apply]
    exact hv_ortho c₁ c₂
  have hρ_eq : purifiedMarginalLL (weakPairOp N η) β =
      U * Matrix.diagonal (fun c => (((4 : ℝ) ^ N * (coeff4 c) ^ 2 / Z_beta (weakPairOp N η) β : ℝ) : ℂ)) * Uᴴ := by
    unfold purifiedMarginalLL
    rw [hA_eq4]
    have hrear : bipartiteRearrange (∑ c : Fin N → Bool × Bool, (coeff4 c : ℂ) • (XL4 c ⊗ₖ XL4 c)) =
        ∑ c : Fin N → Bool × Bool, (coeff4 c : ℂ) • M4 c := by
      ext ⟨iL, jL⟩ ⟨iR, jR⟩
      simp [bipartiteRearrange, M4, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    rw [hrear, Matrix.conjTranspose_sum, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    ext p q
    have hinner : ∀ c₁ c₂ : Fin N → Bool × Bool,
        (M4 c₁ * (M4 c₂)ᴴ) p q =
        if c₁ = c₂ then ((2 : ℂ) ^ N) * (XL4 c₁ p.1 p.2 * star (XL4 c₁ q.1 q.2)) else 0 := by
      intro c₁ c₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M4, Matrix.of_apply, StarMul.star_mul]
      calc ∑ r : Qubits N × Qubits N,
              (XL4 c₁ p.1 p.2 * XL4 c₁ r.1 r.2) * (star (XL4 c₂ r.1 r.2) * star (XL4 c₂ q.1 q.2))
          = (XL4 c₁ p.1 p.2 * star (XL4 c₂ q.1 q.2)) *
              ∑ r : Qubits N × Qubits N, star (XL4 c₂ r.1 r.2) * XL4 c₁ r.1 r.2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        _ = (XL4 c₁ p.1 p.2 * star (XL4 c₂ q.1 q.2)) * ((XL4 c₂)ᴴ * XL4 c₁).trace := by
              congr 1; rw [Fintype.sum_prod_type, Finset.sum_comm]
              simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        _ = _ := by
              rw [hXL4_orthonorm]
              by_cases h12 : c₁ = c₂
              · subst h12; simp; ring
              · rw [if_neg (Ne.symm h12), if_neg h12, mul_zero]
    have hL_eval : (((Z_beta (weakPairOp N η) β : ℂ)⁻¹) •
        ∑ x : Fin N → Bool × Bool, ∑ x_1 : Fin N → Bool × Bool,
          ((coeff4 x : ℂ) * star (coeff4 x_1 : ℂ)) • (M4 x * (M4 x_1)ᴴ)) p q =
        ∑ c₁ : Fin N → Bool × Bool, ((Z_beta (weakPairOp N η) β : ℂ)⁻¹) *
          ((coeff4 c₁ : ℂ) * (coeff4 c₁ : ℂ) * ((2 : ℂ) ^ N * (XL4 c₁ p.1 p.2 * star (XL4 c₁ q.1 q.2)))) := by
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Matrix.sum_apply]
      congr 1
      rw [Finset.sum_eq_single c₁]
      · rw [Matrix.smul_apply, smul_eq_mul, hinner c₁ c₁, if_pos rfl,
          Complex.star_def, Complex.conj_ofReal]
      · intro c₂ _ hc2
        rw [Matrix.smul_apply, smul_eq_mul, hinner c₁ c₂, if_neg (Ne.symm hc2), mul_zero]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hR_eval : (U * Matrix.diagonal (fun c =>
        (((4 : ℝ) ^ N * (coeff4 c) ^ 2 / Z_beta (weakPairOp N η) β : ℝ) : ℂ)) * Uᴴ) p q =
        ∑ c₁ : Fin N → Bool × Bool,
          (v c₁ p * (((4 : ℝ) ^ N * (coeff4 c₁) ^ 2 / Z_beta (weakPairOp N η) β : ℝ) : ℂ)) *
            star (v c₁ q) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      simp [U]
    refine hL_eval.trans ?_
    rw [hR_eval]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    have hs : ((Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℂ) = ((2 : ℂ) ^ N)⁻¹ := by
      have hr : (Real.sqrt ((2 : ℝ) ^ N))⁻¹ * (Real.sqrt ((2 : ℝ) ^ N))⁻¹ = ((2 : ℝ) ^ N)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      have hcast : (((Real.sqrt ((2 : ℝ) ^ N))⁻¹ * (Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℝ) : ℂ) =
          ((((2 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) := congrArg (fun r : ℝ => (r : ℂ)) hr
      simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
        Complex.ofReal_ofNat] using hcast
    have h2n : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N two_ne_zero
    have hconj_s : star ((Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℂ) = ((Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    simp only [v, StarMul.star_mul]
    rw [hconj_s]
    push_cast
    have h1 : (((Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℂ)) *
        ((2 : ℂ) ^ N * (2 : ℂ) ^ N) = (2 : ℂ) ^ N := by
      rw [hs]; field_simp [h2n]
    have h4eq : (4 : ℂ) ^ N = (2 : ℂ) ^ N * (2 : ℂ) ^ N := by rw [← mul_pow]; norm_num
    calc ((Z_beta (weakPairOp N η) β : ℂ)⁻¹) *
            ((coeff4 c₁ : ℂ) * (coeff4 c₁ : ℂ) * ((2 : ℂ) ^ N * (XL4 c₁ p.1 p.2 * star (XL4 c₁ q.1 q.2))))
        = (((Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℂ)) *
            ((2 : ℂ) ^ N * (2 : ℂ) ^ N) * (coeff4 c₁ : ℂ) ^ 2 / (Z_beta (weakPairOp N η) β : ℂ) *
            (XL4 c₁ p.1 p.2 * star (XL4 c₁ q.1 q.2)) := by
            rw [h1]; ring
      _ = _ := by rw [h4eq]; ring
  -- Reindex `U` by `eQ` to a square unitary matrix, showing the eigenvalues match `4^N (coeff4 c)^2 / Z_β`.
  let Usq : Matrix (Qubits N × Qubits N) (Qubits N × Qubits N) ℂ :=
    Matrix.of fun p q => U p (eQ.symm q)
  have hUsq_l : Usqᴴ * Usq = 1 := by
    ext q1 q2
    have h := congrArg (fun M : Matrix _ _ ℂ => M (eQ.symm q1) (eQ.symm q2)) hUsU
    simpa [Usq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hUsq_r : Usq * Usqᴴ = 1 := Matrix.mul_eq_one_comm.mp hUsq_l
  let Usq_u : Matrix.unitaryGroup (Qubits N × Qubits N) ℂ :=
    ⟨Usq, Matrix.mem_unitaryGroup_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using hUsq_r)⟩
  have hchar : (purifiedMarginalLL (weakPairOp N η) β).charpoly =
      ∏ q : Qubits N × Qubits N, (Polynomial.X - Polynomial.C (((4 : ℝ) ^ N * (coeff4 (eQ.symm q)) ^ 2 /
        Z_beta (weakPairOp N η) β : ℝ) : ℂ)) := by
    have hconj : purifiedMarginalLL (weakPairOp N η) β =
        (Usq_u : Matrix (Qubits N × Qubits N) (Qubits N × Qubits N) ℂ) *
        Matrix.diagonal (fun q => (((4 : ℝ) ^ N * (coeff4 (eQ.symm q)) ^ 2 /
          Z_beta (weakPairOp N η) β : ℝ) : ℂ)) *
        (Usq_u : Matrix (Qubits N × Qubits N) (Qubits N × Qubits N) ℂ)ᴴ := by
      rw [hρ_eq]; ext p q
      have hL : (U * Matrix.diagonal (fun c => (((4 : ℝ) ^ N * (coeff4 c) ^ 2 /
          Z_beta (weakPairOp N η) β : ℝ) : ℂ)) * Uᴴ) p q =
          ∑ c : Fin N → Bool × Bool, (v c p * (((4 : ℝ) ^ N * (coeff4 c) ^ 2 /
            Z_beta (weakPairOp N η) β : ℝ) : ℂ)) * star (v c q) := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]; simp [U]
      have hR : ((Usq_u : Matrix (Qubits N × Qubits N) (Qubits N × Qubits N) ℂ) *
          Matrix.diagonal (fun r => (((4 : ℝ) ^ N * (coeff4 (eQ.symm r)) ^ 2 /
            Z_beta (weakPairOp N η) β : ℝ) : ℂ)) *
          (Usq_u : Matrix (Qubits N × Qubits N) (Qubits N × Qubits N) ℂ)ᴴ) p q =
          ∑ r : Qubits N × Qubits N, (v (eQ.symm r) p * (((4 : ℝ) ^ N * (coeff4 (eQ.symm r)) ^ 2 /
            Z_beta (weakPairOp N η) β : ℝ) : ℂ)) * star (v (eQ.symm r) q) := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]; simp [Usq_u, Usq, U]
      rw [hL, hR]
      exact (eQ.symm.sum_comp (fun c => (v c p * (((4 : ℝ) ^ N * (coeff4 c) ^ 2 /
        Z_beta (weakPairOp N η) β : ℝ) : ℂ)) * star (v c q))).symm
    rw [hconj, unitary_conj_diagonal_charpoly Usq_u]
  have heig_ms : Multiset.map (purifiedMarginalLL_isHermitian (weakPairOp N η) β).eigenvalues Finset.univ.val =
      Multiset.map (fun c : Fin N → Bool × Bool => (4 : ℝ) ^ N * (coeff4 c) ^ 2 / Z_beta (weakPairOp N η) β) Finset.univ.val := by
    have h1 := hermitian_charpoly_eq (purifiedMarginalLL_isHermitian (weakPairOp N η) β)
    rw [h1] at hchar
    have hroots := congrArg Polynomial.roots hchar
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _),
        Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)] at hroots
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hroots
    have hre := congrArg (Multiset.map Complex.re) hroots
    simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hre
    refine hre.trans ?_
    have hm : Finset.univ.val.map (fun q => (4 : ℝ) ^ N * (coeff4 (eQ.symm q)) ^ 2 / Z_beta (weakPairOp N η) β) =
        (Finset.univ.val.map eQ.symm).map (fun c => (4 : ℝ) ^ N * (coeff4 c) ^ 2 / Z_beta (weakPairOp N η) β) := by
      rw [Multiset.map_map]; rfl
    rw [hm]
    congr 1
    have hmap : Finset.univ.map eQ.symm.toEmbedding = (Finset.univ : Finset (Fin N → Bool × Bool)) := by
      ext c; simp
    have hv := congrArg Finset.val hmap
    rw [Finset.map_val] at hv; exact hv
  unfold purifiedRenyi renyiEntropy
  rw [if_neg hα1]
  have hsum_eq : ∑ q : Qubits N × Qubits N,
      ((purifiedMarginalLL_isHermitian (weakPairOp N η) β).eigenvalues q) ^ α =
      ∑ b : Fin N → Bool, ((4 : ℝ) ^ N * (coeff b) ^ 2 / Z_beta (weakPairOp N η) β) ^ α := by
    have hm := congrArg (fun ms : Multiset ℝ => (ms.map (fun r => r ^ α)).sum) heig_ms
    simp only [Multiset.map_map, Function.comp_def] at hm
    have h1 : ∑ q : Qubits N × Qubits N,
        ((purifiedMarginalLL_isHermitian (weakPairOp N η) β).eigenvalues q) ^ α =
        ∑ c : Fin N → Bool × Bool, ((4 : ℝ) ^ N * (coeff4 c) ^ 2 / Z_beta (weakPairOp N η) β) ^ α := by
      simpa only [Finset.sum_eq_multiset_sum] using hm
    have hsub : ∑ c ∈ Finset.univ.image emb,
        ((4 : ℝ) ^ N * (coeff4 c) ^ 2 / Z_beta (weakPairOp N η) β) ^ α =
        ∑ c : Fin N → Bool × Bool,
          ((4 : ℝ) ^ N * (coeff4 c) ^ 2 / Z_beta (weakPairOp N η) β) ^ α := by
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
      have hnot : ¬ ∀ k : Fin N, (c k).2 = false := fun hall =>
        hc (Finset.mem_image.mpr ⟨fun k => (c k).1, Finset.mem_univ _,
          funext fun k => Prod.ext rfl (hall k).symm⟩)
      simp [coeff4, if_neg hnot, Real.zero_rpow hα.ne']
    rw [h1, ← hsub, Finset.sum_image (fun b1 _ b2 _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun b _ => by simp [coeff4, emb]
  rw [hsum_eq, hprob_sum, Real.log_pow]
  ring

/-- `weakPairOp N η` is Hermitian. -/
lemma weakPairOp_isHermitian (N : ℕ) (η : ℝ) : (weakPairOp N η).IsHermitian := by
  unfold weakPairOp
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [Complex.star_def, Complex.conj_ofReal]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  ext ⟨aL, aR⟩ ⟨bL, bR⟩
  simp only [pairXX, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, StarMul.star_mul]
  have hX : ∀ p q : Fin N → Fin 2,
      star (if ∀ k ≠ j, q k = p k then pauliX (q j) (p j) else 0) =
      if ∀ k ≠ j, p k = q k then pauliX (p j) (q j) else 0 := fun p q => by
    by_cases h : ∀ k ≠ j, p k = q k
    · rw [if_pos (fun k hk => (h k hk).symm), if_pos h]
      exact congrArg (fun M : Matrix _ _ ℂ => M (p j) (q j)) pauliX_isHermitian.eq
    · rw [if_neg (fun h' => h fun k hk => (h' k hk).symm), if_neg h, star_zero]
  change star (if ∀ k ≠ j, bR k = aR k then pauliX (bR j) (aR j) else 0) *
         star (if ∀ k ≠ j, bL k = aL k then pauliX (bL j) (aL j) else 0) = _
  rw [hX aR bR, hX aL bL, mul_comm]

set_option maxHeartbeats 400000 in
/-- **Theorem 4** (`thm:isit_tight`, `thm_tight`):
    Sharpness at `α = 1/2` via the `2N`-qubit weak-pair family `H_N`:
    1. Equality `S_{1/2} = C_β = β · η - N · log (cosh (β · η / N))`.
    2. For `β > 0`, `η > 0`, `0 < α < 1/2`: `S_α → ∞` while `S_{1/2} → β · η`.
    3. For `β · η ≥ 1`, `N = ⌊β · η⌋`: `c_tight · β · η ≤ S_α` for all `α ≥ 1/2` (and `S_∞`). -/
theorem thm_tight_item1 (N : ℕ) (hN : 1 ≤ N) {η β : ℝ} (hη : 0 < η) (hβ : 0 ≤ β) :
    let H := weakPairOp N η
    purifiedRenyi H β (1 / 2) = β * η - (N : ℝ) * Real.log (Real.cosh (β * η / (N : ℝ))) ∧
    sepCost H β = β * η - (N : ℝ) * Real.log (Real.cosh (β * η / (N : ℝ))) := by
  intro H
  have hH : H.IsHermitian := weakPairOp_isHermitian N η
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set x := β * η / (2 * (N : ℝ))
  have hx_nn : 0 ≤ x := by positivity
  have hf := weakPair_renyi_formula N hN hβ hη (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hS_half : purifiedRenyi H β (1 / 2) = β * η - (N : ℝ) * Real.log (Real.cosh (β * η / (N : ℝ))) := by
    rw [hf]
    have hsum : Real.sqrt (Real.cosh x ^ 2 / Real.cosh (2 * x)) +
        Real.sqrt (Real.sinh x ^ 2 / Real.cosh (2 * x)) =
        Real.exp x / Real.sqrt (Real.cosh (2 * x)) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_div (sq_nonneg _),
          Real.sqrt_sq (Real.cosh_pos x).le, Real.sqrt_sq (real_sinh_nonneg hx_nn),
          ← add_div, Real.cosh_eq, Real.sinh_eq]
      ring
    simp_rw [← Real.sqrt_eq_rpow]
    rw [hsum, Real.log_div (Real.exp_pos x).ne' (Real.sqrt_pos.mpr (Real.cosh_pos _)).ne',
        Real.log_exp, Real.log_sqrt (Real.cosh_pos _).le]
    have h2x : 2 * x = β * η / (N : ℝ) := by simp [x]; field_simp [hNpos.ne']; ring
    rw [h2x]; simp only [x]; field_simp [hNpos.ne']; ring
  -- Now prove `sepCost H β = S_{1/2}` using Corollary 1 lower bound + `(0, 0, H)` upper bound!
  have hC_ge : purifiedRenyi H β (1 / 2) ≤ sepCost H β :=
    (cor_var hH hβ le_rfl (DecompTriple.trivial hH)).1
  have hC_le : sepCost H β ≤ β * η - (N : ℝ) * Real.log (Real.cosh (β * η / (N : ℝ))) := by
    refine (sepCost_le_obj hH hβ (DecompTriple.trivial hH)).trans ?_
    unfold sepCostObj DecompTriple.trivial
    rw [show decoupledOp (0 : Matrix (Qubits N) (Qubits N) ℂ) 0 = 0 by
      simp [decoupledOp, Matrix.zero_kronecker, Matrix.kronecker_zero]]
    have hZ0 : Z_beta (0 : Matrix (Qubits N × Qubits N) (Qubits N × Qubits N) ℂ) β = (4 : ℝ) ^ N := by
      unfold Z_beta boltzmannOp
      rw [smul_zero, NormedSpace.exp_zero]
      simp only [Matrix.trace_one, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, Complex.natCast_re]
      push_cast; rw [← mul_pow]; norm_num
    have hZN : Z_beta H β = (4 : ℝ) ^ N * Real.cosh (β * η / (N : ℝ)) ^ N := by
      have harg : (-(β : ℝ) : ℂ) • H = ∑ j : Fin N, ((-((2 * x : ℝ) : ℂ)) • pairXX N j) := by
        unfold H weakPairOp
        rw [smul_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; simp [x]; ring
      have h2x : 2 * x = β * η / (N : ℝ) := by simp [x]; field_simp [hNpos.ne']; ring
      -- Use the exact formula `Z_β(H_N) = (4 cosh(2x))^N` from `pairXX` commuting factorization:
      rw [show Z_beta H β = (4 * Real.cosh (2 * x)) ^ N by
        have htr_id : ∀ s : Finset (Fin N),
            (NormedSpace.exp ℂ (∑ j ∈ s, ((-((2 * x : ℝ) : ℂ)) • pairXX N j))).trace =
              ((4 : ℂ) ^ N) * (Real.cosh (2 * x) : ℂ) ^ s.card := by
          intro s
          -- Induction via `s.powerset` expansion; only `b = ∅` has nonzero trace!
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty, NormedSpace.exp_zero, Matrix.trace_one, Fintype.card_prod,
              Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_empty, pow_zero, mul_one]
            push_cast; rw [← mul_pow]; norm_num
          | @insert a s ha ih =>
            -- Same `pairXX` expansion shows `Tr(pairXX_a * prod_{j ∈ s}) = 0` since `pauliX` is traceless!
            rw [Finset.sum_insert ha, Finset.card_insert_of_not_mem ha, pow_succ]
            have hcomm : Commute ((-((2 * x : ℝ) : ℂ)) • pairXX N a) (∑ j ∈ s, ((-((2 * x : ℝ) : ℂ)) • pairXX N j)) :=
              Commute.sum_right _ _ _ fun j _ => Commute.smul_left (Commute.smul_right (pairXX_comm N a j) _) _
            rw [exp_add_of_commute_matrix hcomm, boltzmannOp_pairXX,
              sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_sub,
              Matrix.trace_smul, Matrix.trace_smul, ih]
            have htr0 : (pairXX N a * NormedSpace.exp ℂ (∑ j ∈ s, ((-((2 * x : ℝ) : ℂ)) • pairXX N j))).trace = 0 := by
              -- Every entry on the diagonal flips qubit `a`, whereas all `j ∈ s` leave qubit `a` untouched!
              have hflip : ∀ (M : Matrix (Qubits N × Qubits N) (Qubits N × Qubits N) ℂ),
                  (∀ p q, M p q ≠ 0 → p.1 a = q.1 a) → (pairXX N a * M).trace = 0 := fun M hM => by
                simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
                refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
                by_cases hmq : M q p = 0
                · simp [hmq]
                · have ha_eq := hM q p hmq
                  simp only [pairXX, Matrix.kroneckerMap_apply]
                  by_cases hc : ∀ k ≠ a, p.1 k = q.1 k
                  · rw [if_pos hc, ha_eq,
                      (show ∀ y : Fin 2, pauliX y y = 0 from fun y => by fin_cases y <;> simp [pauliX]) (p.1 a),
                      zero_mul, zero_mul]
                  · simp [hc]
              refine hflip _ ?_
              -- Any matrix generated by `∑_{j ∈ s}` with `a ∉ s` preserves coordinate `a` on left qubits.
              have hpres : ∀ (t : Finset (Fin N)), a ∉ t →
                  ∀ p q, (NormedSpace.exp ℂ (∑ j ∈ t, ((-((2 * x : ℝ) : ℂ)) • pairXX N j))) p q ≠ 0 →
                    p.1 a = q.1 a := by
                intro t hat
                induction t using Finset.induction_on with
                | empty =>
                  intro p q hne; simp [NormedSpace.exp_zero, Matrix.one_apply] at hne; exact congrFun (congrArg Prod.fst hne) a
                | @insert b t hb iht =>
                  have hba : b ≠ a := fun he => hat (he ▸ Finset.mem_insert_self b t)
                  have hat' : a ∉ t := fun h => hat (Finset.mem_insert_of_mem h)
                  rw [Finset.sum_insert hb]
                  have hcb : Commute ((-((2 * x : ℝ) : ℂ)) • pairXX N b) (∑ j ∈ t, ((-((2 * x : ℝ) : ℂ)) • pairXX N j)) :=
                    Commute.sum_right _ _ _ fun j _ => Commute.smul_left (Commute.smul_right (pairXX_comm N b j) _) _
                  rw [exp_add_of_commute_matrix hcb, boltzmannOp_pairXX]
                  intro p q hne
                  by_contra hneq
                  apply hne
                  have h1 : (NormedSpace.exp ℂ (∑ j ∈ t, ((-((2 * x : ℝ) : ℂ)) • pairXX N j))) p q = 0 :=
                    by_contra fun h => hneq (iht hat' p q h)
                  have h2 : (pairXX N b * NormedSpace.exp ℂ (∑ j ∈ t, ((-((2 * x : ℝ) : ℂ)) • pairXX N j))) p q = 0 := by
                    rw [Matrix.mul_apply]
                    refine Finset.sum_eq_zero fun r _ => ?_
                    by_cases hpr : pairXX N b p r = 0
                    · rw [hpr, zero_mul]
                    · have hpa : p.1 a = r.1 a := by
                        simp only [pairXX, Matrix.kroneckerMap_apply] at hpr
                        by_cases hc : ∀ k ≠ b, p.1 k = r.1 k
                        · exact hc a (Ne.symm hba)
                        · simp [hc] at hpr
                      have hrq : (NormedSpace.exp ℂ (∑ j ∈ t, ((-((2 * x : ℝ) : ℂ)) • pairXX N j))) r q = 0 :=
                        by_contra fun h => hneq (hpa.trans (iht hat' r q h))
                      rw [hrq, mul_zero]
                  rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
                    Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
                    smul_eq_mul, smul_eq_mul, h1, h2, mul_zero, mul_zero, sub_self]
              exact hpres s ha
            rw [htr0, smul_zero, sub_zero, smul_eq_mul]; ring
        unfold Z_beta boltzmannOp
        rw [harg, htr_id Finset.univ, Finset.card_fin]
        have hre : (((4 : ℂ) ^ N) * (Real.cosh (2 * x) : ℂ) ^ N).re =
            (4 : ℝ) ^ N * Real.cosh (2 * x) ^ N := by
          have : ((4 : ℂ) ^ N) * (Real.cosh (2 * x) : ℂ) ^ N =
              (((4 : ℝ) ^ N * Real.cosh (2 * x) ^ N : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.ofReal_re]
        rw [hre, mul_pow]]
      rw [h2x, mul_pow]
    have hH_pi : projCrossNormInf H ≤ η := by
      unfold H weakPairOp
      have hsm := projCrossNormInf_real_smul_le (η / (N : ℝ)) (∑ j : Fin N, pairXX N j)
      rw [abs_of_pos (div_pos hη hNpos)] at hsm
      have hsum : projCrossNormInf (∑ j : Fin N, pairXX N j) ≤ (N : ℝ) := by
        refine (projCrossNormInf_sum_le Finset.univ _).trans ?_
        calc ∑ j : Fin N, projCrossNormInf (pairXX N j)
            ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                change projCrossNormInf (Matrix.of (fun r s : Qubits N => if ∀ k ≠ j, r k = s k then pauliX (r j) (s j) else 0) ⊗ₖ
                  Matrix.of (fun r s : Qubits N => if ∀ k ≠ j, r k = s k then pauliX (r j) (s j) else 0)) ≤ 1
                refine (projCrossNormInf_kronecker_le _ _).trans ?_
                let Xj : Matrix (Qubits N) (Qubits N) ℂ :=
                  Matrix.of fun r s : Qubits N => if ∀ k ≠ j, r k = s k then pauliX (r j) (s j) else 0
                have hXop : opNorm Xj ≤ 1 := by
                  have hfl : ∀ y : Fin 2, (if (if y = 0 then (1 : Fin 2) else 0) = 0 then 1 else 0) = y :=
                    fun y => by fin_cases y <;> simp
                  have hpx_ne : ∀ y z : Fin 2, z ≠ (if y = 0 then 1 else 0) → z = y :=
                    fun y z h => by fin_cases y <;> fin_cases z <;> simp_all
                  have hpx0 : ∀ y : Fin 2, pauliX y y = 0 :=
                    fun y => by fin_cases y <;> simp [pauliX]
                  refine opNorm_le_of_mulVec Xj zero_le_one fun v => ?_
                  rw [one_mul]
                  let flip : Qubits N → Qubits N := fun r => Function.update r j (if r j = 0 then 1 else 0)
                  have hflip_inv : Function.Involutive flip := fun r => by
                    funext k; by_cases hk : k = j
                    · rw [hk]; simp only [flip, Function.update_self]; exact hfl (r j)
                    · simp [flip, Function.update_of_ne hk]
                  have hsq : ‖Matrix.toEuclideanLin Xj v‖ ^ 2 = ‖v‖ ^ 2 := by
                    rw [euclidean_norm_sq, euclidean_norm_sq]
                    refine (Equiv.ofBijective flip hflip_inv.bijective).sum_comp _ |>.symm.trans ?_
                    refine Finset.sum_congr rfl fun r _ => ?_
                    congr 1
                    simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Xj, Matrix.of_apply]
                    have hmv : (∑ s : Qubits N, (if ∀ k ≠ j, flip r k = s k then pauliX (flip r j) (s j) else 0) * v s) = v r := by
                      rw [Finset.sum_eq_single r]
                      · have hcond : ∀ k ≠ j, flip r k = r k := fun k hk => by simp [flip, Function.update_of_ne hk]
                        have hpxf : pauliX (flip r j) (r j) = 1 := by
                          simp only [flip, Function.update_self]
                          exact (show ∀ y : Fin 2, pauliX (if y = 0 then 1 else 0) y = 1 from fun y => by fin_cases y <;> simp [pauliX]) (r j)
                        rw [if_pos hcond, hpxf, one_mul]
                      · intro s _ hs
                        by_cases hc : ∀ k ≠ j, flip r k = s k
                        · have hne : s j ≠ r j := fun he => hs (funext fun k =>
                            if hk : k = j then by rw [hk]; exact he
                            else by rw [← hc k hk]; simp [flip, Function.update_of_ne hk])
                          have hsr : s j = flip r j := by
                            apply hpx_ne (flip r j) (s j)
                            have hrj : (if r j = 0 then (0 : Fin 2) else 1) = r j :=
                              (show ∀ y : Fin 2, (if y = 0 then (0 : Fin 2) else 1) = y from
                                fun y => by fin_cases y <;> rfl) (r j)
                            simpa [flip, Function.update_self, hfl (r j), hrj] using hne
                          rw [if_pos hc, hsr, hpx0 (flip r j), zero_mul]
                        · rw [if_neg hc, zero_mul]
                      · intro hc; exact absurd (Finset.mem_univ _) hc
                    exact hmv
                  nlinarith [norm_nonneg (Matrix.toEuclideanLin Xj v), norm_nonneg v]
                have hnn := opNorm_nonneg Xj
                change opNorm Xj * opNorm Xj ≤ 1
                nlinarith [hXop, hnn]
          _ = (N : ℝ) := by simp [Finset.sum_const]
      exact hsm.trans (by
        calc (η / (N : ℝ)) * projCrossNormInf (∑ j : Fin N, pairXX N j)
            ≤ (η / (N : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (div_pos hη hNpos).le
          _ = η := div_mul_cancel₀ η hNpos.ne')
    rw [hZ0, hZN]
    have hdiv : (4 : ℝ) ^ N / ((4 : ℝ) ^ N * Real.cosh (β * η / (N : ℝ)) ^ N) =
        (Real.cosh (β * η / (N : ℝ)) ^ N)⁻¹ := by
      have h4 : (4 : ℝ) ^ N ≠ 0 := by positivity
      have hc : Real.cosh (β * η / (N : ℝ)) ^ N ≠ 0 := pow_ne_zero N (Real.cosh_pos _).ne'
      field_simp [h4, hc]
    rw [hdiv, Real.log_inv, Real.log_pow]
    nlinarith
  exact ⟨hS_half, le_antisymm hC_le (hS_half ▸ hC_ge)⟩

set_option maxHeartbeats 400000 in
/-- **Theorem 4(2)** (`thm:isit_tight`, item 2):
    For fixed `β, η > 0` and `0 < α < 1/2`, `S_α(Ψ_β^{(N)}; L L̄) → ∞` as `N → ∞`,
    whereas `S_{1/2}(Ψ_β^{(N)}; L L̄) → β · η`. -/
theorem thm_tight_item2 {β η α : ℝ} (hβ : 0 < β) (hη : 0 < η) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    Tendsto (fun N : ℕ => purifiedRenyi (weakPairOp (N + 1) η) β α) atTop atTop ∧
    Tendsto (fun N : ℕ => purifiedRenyi (weakPairOp (N + 1) η) β (1 / 2)) atTop (nhds (β * η)) := by
  constructor
  · -- Lower bound: `p_-(x_N)^α ≥ (x_N² / cosh(2 x_N))^α`, `p_+(x_N)^α ≥ (1 - tanh²(x_N))^α ≥ 1 - x_N²`.
    -- Thus `log(p_+^α + p_-^α) ≥ c₀ * N^{-2α}` for large `N`, so `N / (1 - α) * log(...) ≥ c₁ * N^{1 - 2α} → ∞`!
    rw [Filter.tendsto_atTop_atTop]
    intro M
    have h12 : 0 < 1 - 2 * α := by linarith
    have h1a : 0 < 1 - α := by linarith
    have hlog_final : ∀ n' : ℕ, 1 ≤ n' →
        let x' := β * η / (2 * (n' : ℝ))
        x' ≤ 1 / 4 →
        16 * x' ^ (2 - 2 * α) ≤ 1 →
        x' ^ (2 * α) / 8 ≤
          Real.log ((Real.cosh x' ^ 2 / Real.cosh (2 * x')) ^ α +
                    (Real.sinh x' ^ 2 / Real.cosh (2 * x')) ^ α) := by
      intro n' hn' x' hx' hsmall
      have hn'p : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'
      have hx'p : 0 < x' := by positivity
      set pP := Real.cosh x' ^ 2 / Real.cosh (2 * x')
      set pM := Real.sinh x' ^ 2 / Real.cosh (2 * x')
      have hch_le' : Real.cosh (2 * x') ≤ 2 := by
        rw [Real.cosh_eq]
        have h1 : Real.exp (2 * x') ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-(2 * x')) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        linarith
      have hsh_ge' : x' ≤ Real.sinh x' := by
        have hm : Monotone (fun t : ℝ => Real.sinh t - t) :=
          monotone_of_deriv_nonneg
            (fun t => ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).differentiableAt)
            (fun t => by
              have hd : deriv (fun s : ℝ => Real.sinh s - s) t = Real.cosh t - 1 :=
                ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).deriv
              rw [hd]
              have h1 : 1 ≤ Real.cosh t := by
                rw [Real.cosh_eq]
                have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
                nlinarith [sq_nonneg (Real.exp t - 1), Real.exp_pos t, Real.exp_pos (-t)]
              linarith)
        have h0 : Real.sinh 0 - 0 ≤ Real.sinh x' - x' := hm hx'p.le
        rw [Real.sinh_zero, sub_zero] at h0; linarith
      have hpM_ge1 : (x' ^ 2 / 2) ^ α ≤ pM ^ α :=
        Real.rpow_le_rpow (by positivity)
          (div_le_div₀ (sq_nonneg _) (by nlinarith) (Real.cosh_pos _) hch_le') hα0.le
      have hpM_ge2 : x' ^ (2 * α) / 2 ≤ pM ^ α := by
        refine le_trans ?_ hpM_ge1
        rw [Real.div_rpow (sq_nonneg x') (by norm_num), ← Real.rpow_natCast x' 2, ← Real.rpow_mul hx'p.le]
        have h2a : (2 : ℝ) ^ α ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2)
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx'p.le _) (by positivity) h2a
      have hp_sum' : pP + pM = 1 := by
        simp only [pP, pM, ← add_div]
        have hch : Real.cosh x' ^ 2 + Real.sinh x' ^ 2 = Real.cosh (2 * x') := by
          rw [Real.cosh_eq, Real.sinh_eq, Real.cosh_eq]
          have he1 : Real.exp x' * Real.exp x' = Real.exp (2 * x') := by rw [← Real.exp_add]; congr 1; ring
          have he2 : Real.exp (-x') * Real.exp (-x') = Real.exp (-(2 * x')) := by rw [← Real.exp_add]; congr 1; ring
          have he3 : Real.exp x' * Real.exp (-x') = 1 := by rw [← Real.exp_add]; simp
          nlinarith
        rw [hch, div_self (Real.cosh_pos _).ne']
      have hpP_ge' : 1 - pM ≤ pP ^ α := by
        calc 1 - pM = pP := by linarith
          _ = pP ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ pP ^ α := Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith [show 0 ≤ pM by positivity]) (by linarith)
      have hpM_le' : pM ≤ 4 * x' ^ 2 := by
        have hsh_le : Real.sinh x' ≤ 2 * x' := by
          rw [Real.sinh_eq]
          have hb := Real.exp_bound (x := x') (n := 2) (by rw [abs_of_pos hx'p]; linarith) (by norm_num)
          have h1 : Real.exp x' ≤ 1 + x' + x' ^ 2 := by
            have hs : ∑ m ∈ Finset.range 2, x' ^ m / (m.factorial : ℝ) = 1 + x' := by
              simp [Finset.sum_range_succ, Nat.factorial]
            rw [hs, abs_of_pos hx'p] at hb
            have hv : ((2 : ℕ).succ : ℝ) / ((2 : ℕ).factorial * (2 : ℕ) : ℝ) = 3 / 4 := by norm_num [Nat.factorial]
            rw [hv] at hb; nlinarith [(abs_le.mp hb).2]
          have h2 : 1 - x' ≤ Real.exp (-x') := by linarith [Real.add_one_le_exp (-x')]
          nlinarith
        have hch1 : 1 ≤ Real.cosh (2 * x') := by
          rw [Real.cosh_eq]
          have : Real.exp (2 * x') * Real.exp (-(2 * x')) = 1 := by rw [← Real.exp_add]; simp
          nlinarith [sq_nonneg (Real.exp (2 * x') - 1), Real.exp_pos (2 * x'), Real.exp_pos (-(2 * x'))]
        calc pM ≤ Real.sinh x' ^ 2 / 1 := div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one hch1
          _ ≤ (2 * x') ^ 2 := by rw [div_one]; nlinarith [real_sinh_nonneg hx'p.le]
          _ = 4 * x' ^ 2 := by ring
      have h4x_le : 4 * x' ^ 2 ≤ x' ^ (2 * α) / 4 := by
        have hmul : x' ^ (2 * α) * x' ^ (2 - 2 * α) = x' ^ 2 := by
          rw [← Real.rpow_add hx'p]; convert Real.rpow_natCast x' 2 using 2; ring
        have := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hx'p.le (2 * α))
        linarith
      set u := pP ^ α + pM ^ α - 1
      have hu_ge : x' ^ (2 * α) / 4 ≤ u := by simp only [u]; linarith
      have hu_nn : 0 ≤ u := le_trans (by positivity) hu_ge
      have hu_le1 : u ≤ 1 := by
        have h1 : pP ^ α ≤ 1 := Real.rpow_le_one (by positivity) (by linarith [show 0 ≤ pM by positivity]) hα0.le
        have h2 : pM ^ α ≤ 1 := Real.rpow_le_one (by positivity) (by linarith [show 0 ≤ pP by positivity]) hα0.le
        linarith [show u = pP ^ α + pM ^ α - 1 from rfl]
      have hlog : u / 2 ≤ Real.log (1 + u) := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + u))
        rw [Real.log_inv] at h1
        have h2 : u / (1 + u) = 1 - (1 + u)⁻¹ := by field_simp [show 1 + u ≠ 0 by linarith]
        have h3 : u / 2 ≤ u / (1 + u) := div_le_div_of_nonneg_left hu_nn (by linarith) (by linarith)
        linarith
      rw [show 1 + u = pP ^ α + pM ^ α by ring] at hlog
      linarith
    -- Close the `atTop` proof cleanly using `hlog_final`!
    obtain ⟨Na, hNa⟩ := exists_nat_gt (2 * β * η)
    have h16_pos : 0 < (1 / 16 : ℝ) ^ ((2 - 2 * α)⁻¹) := Real.rpow_pos_of_pos (by norm_num) _
    obtain ⟨Nb, hNb⟩ := exists_nat_gt (β * η / (2 * (1 / 16 : ℝ) ^ ((2 - 2 * α)⁻¹)))
    obtain ⟨Nc, hNc⟩ := exists_nat_gt ((max M 1 / ((β * η / 2) ^ (2 * α) / (8 * (1 - α)))) ^ ((1 - 2 * α)⁻¹))
    refine ⟨max Na (max Nb Nc), fun N hN => ?_⟩
    set n' := N + 1
    have hn'1 : 1 ≤ n' := Nat.succ_pos N
    have hn'p : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'1
    set x' := β * η / (2 * (n' : ℝ))
    have hx'p : 0 < x' := by positivity
    have hx'_le4 : x' ≤ 1 / 4 := by
      have hgt : 2 * β * η < (n' : ℝ) := by
        have h1 : (Na : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_left Na _).trans hN)
        have h2 : (N : ℝ) < (n' : ℝ) := by simp [n']
        linarith
      simp only [x']; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsmall' : 16 * x' ^ (2 - 2 * α) ≤ 1 := by
      have hgt : β * η / (2 * (1 / 16 : ℝ) ^ ((2 - 2 * α)⁻¹)) < (n' : ℝ) := by
        have h1 : (Nb : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (((le_max_left Nb Nc).trans (le_max_right Na _)).trans hN)
        have h2 : (N : ℝ) < (n' : ℝ) := by simp [n']
        linarith
      have hx_lt : x' ≤ (1 / 16 : ℝ) ^ ((2 - 2 * α)⁻¹) := by
        simp only [x']
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hgt
        linarith
      have hpow : x' ^ (2 - 2 * α) ≤ ((1 / 16 : ℝ) ^ ((2 - 2 * α)⁻¹)) ^ (2 - 2 * α) :=
        Real.rpow_le_rpow hx'p.le hx_lt (by linarith)
      rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (by linarith), Real.rpow_one] at hpow
      linarith
    have hlf := hlog_final n' hn'1 hx'_le4 hsmall'
    have hf' := weakPair_renyi_formula n' hn'1 hβ.le hη hα0 (by linarith)
    rw [hf']
    have hbound_n : (β * η / 2) ^ (2 * α) / (8 * (1 - α)) * (n' : ℝ) ^ (1 - 2 * α) ≤
        (n' : ℝ) / (1 - α) * (x' ^ (2 * α) / 8) := by
      apply le_of_eq
      have hx'_rw : x' = (β * η / 2) * (n' : ℝ)⁻¹ := by simp only [x']; ring
      rw [hx'_rw, Real.mul_rpow (by positivity) (inv_nonneg.mpr hn'p.le),
        Real.inv_rpow hn'p.le, ← Real.rpow_neg hn'p.le]
      have : (n' : ℝ) * (n' : ℝ) ^ (-(2 * α)) = (n' : ℝ) ^ (1 - 2 * α) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n' : ℝ)]
        rw [← Real.rpow_add hn'p]; ring_nf
      rw [← this]; field_simp [h1a.ne']; ring
    have hpow_ge : max M 1 / ((β * η / 2) ^ (2 * α) / (8 * (1 - α))) ≤ (n' : ℝ) ^ (1 - 2 * α) := by
      have hgt : (max M 1 / ((β * η / 2) ^ (2 * α) / (8 * (1 - α)))) ^ ((1 - 2 * α)⁻¹) < (n' : ℝ) := by
        have h1 : (Nc : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (((le_max_right Nb Nc).trans (le_max_right Na _)).trans hN)
        have h2 : (N : ℝ) < (n' : ℝ) := by simp [n']
        linarith
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hgt.le h12.le
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h12.ne', Real.rpow_one] at hr
    have hM_le : M ≤ (β * η / 2) ^ (2 * α) / (8 * (1 - α)) * (n' : ℝ) ^ (1 - 2 * α) := by
      have h1 := mul_le_mul_of_nonneg_left hpow_ge (show 0 ≤ (β * η / 2) ^ (2 * α) / (8 * (1 - α)) by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at h1
      exact (le_max_left M 1).trans h1
    exact hM_le.trans (hbound_n.trans (mul_le_mul_of_nonneg_left hlf (div_nonneg hn'p.le h1a.le)))
  · -- `S_{1/2}(H_{N+1}) = β η - (N+1) log(cosh(β η / (N+1))) → β η`!
    -- Since `1 ≤ cosh t ≤ 1 + t²` for `|t| ≤ 1`, `0 ≤ (N+1) log(cosh(β η/(N+1))) ≤ (β η)² / (N+1) → 0`!
    have heq : ∀ N : ℕ, purifiedRenyi (weakPairOp (N + 1) η) β (1 / 2) =
        β * η - ((N + 1 : ℕ) : ℝ) * Real.log (Real.cosh (β * η / ((N + 1 : ℕ) : ℝ))) := fun N =>
      (thm_tight_item1 (N + 1) (Nat.succ_pos N) hη hβ.le).1
    simp_rw [heq]
    have hrem : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * Real.log (Real.cosh (β * η / ((N + 1 : ℕ) : ℝ))))
        atTop (nhds 0) := by
      have hhi : Tendsto (fun N : ℕ => (β * η) ^ 2 / ((N + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (β * η) ^ 2)).div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards with N
        have hch1 : 1 ≤ Real.cosh (β * η / ((N + 1 : ℕ) : ℝ)) := by
          rw [Real.cosh_eq]
          have h1 : Real.exp (β * η / ((N + 1 : ℕ) : ℝ)) * Real.exp (-(β * η / ((N + 1 : ℕ) : ℝ))) = 1 := by
            rw [← Real.exp_add]; simp
          nlinarith [sq_nonneg (Real.exp (β * η / ((N + 1 : ℕ) : ℝ)) - 1),
            Real.exp_pos (β * η / ((N + 1 : ℕ) : ℝ)), Real.exp_pos (-(β * η / ((N + 1 : ℕ) : ℝ)))]
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hch1)
      · obtain ⟨N0, hN0⟩ := exists_nat_gt (β * η)
        filter_upwards [Filter.eventually_ge_atTop N0] with N hN
        set n := ((N + 1 : ℕ) : ℝ)
        have hn_pos : 0 < n := by positivity
        set t := β * η / n
        have ht_nn : 0 ≤ t := by positivity
        have ht_le1 : t ≤ 1 := (div_le_one hn_pos).mpr (by
          have := Nat.cast_le (α := ℝ).mpr hN
          simp [n]; linarith)
        have hch_le : Real.cosh t ≤ 1 + t ^ 2 := by
          have hb1 := Real.exp_bound (x := t) (n := 2) (by rw [_root_.abs_of_nonneg ht_nn]; exact ht_le1) (by norm_num)
          have hb2 := Real.exp_bound (x := -t) (n := 2) (by rw [abs_neg, _root_.abs_of_nonneg ht_nn]; exact ht_le1) (by norm_num)
          have hs1 : ∑ m ∈ Finset.range 2, t ^ m / (m.factorial : ℝ) = 1 + t := by
            simp [Finset.sum_range_succ, Nat.factorial]
          have hs2 : ∑ m ∈ Finset.range 2, (-t) ^ m / (m.factorial : ℝ) = 1 - t := by
            simp [Finset.sum_range_succ, Nat.factorial]; ring
          rw [hs1, _root_.abs_of_nonneg ht_nn] at hb1
          rw [hs2, abs_neg, _root_.abs_of_nonneg ht_nn] at hb2
          have hv : ((2 : ℕ).succ : ℝ) / ((2 : ℕ).factorial * (2 : ℕ) : ℝ) = 3 / 4 := by norm_num [Nat.factorial]
          rw [hv] at hb1 hb2
          rw [Real.cosh_eq]
          nlinarith [(abs_le.mp hb1).2, (abs_le.mp hb2).2, sq_nonneg t]
        have hlog : Real.log (Real.cosh t) ≤ t ^ 2 :=
          (Real.log_le_sub_one_of_pos (Real.cosh_pos t)).trans (by linarith)
        calc n * Real.log (Real.cosh t) ≤ n * t ^ 2 := mul_le_mul_of_nonneg_left hlog hn_pos.le
          _ = (β * η) ^ 2 / n := by simp [t]; field_simp [hn_pos.ne']; ring
    simpa using (tendsto_const_nhds (x := β * η)).sub hrem

/-- **Theorem 4(3)** (`thm:isit_tight`, item 3):
    For `β · η ≥ 1` and `N = ⌊β · η⌋`, `c_tight · β · η ≤ S_α(Ψ_β^{(N)}; L L̄)` for all `α ≥ 1/2`
    (and `S_∞`), where `c_tight = log (1 + tanh²(1/2)) ≈ 0.194`. -/
theorem thm_tight_item3 {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (hprod : 1 ≤ β * η) :
    let N := Nat.floor (β * η)
    1 ≤ N ∧
    c_tight * (β * η) ≤ purifiedMinEntropy (weakPairOp N η) β ∧
    ∀ α : ℝ, 1 / 2 ≤ α → c_tight * (β * η) ≤ purifiedRenyi (weakPairOp N η) β α := by
  intro N
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hprod).ne'
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_le : (N : ℝ) ≤ β * η := Nat.floor_le (by linarith)
  have hN_gt : β * η < (N : ℝ) + 1 := Nat.lt_floor_add_one (β * η)
  set x := β * η / (2 * (N : ℝ))
  have hx0 : (1 / 2 : ℝ) ≤ x := (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)
  have hx1 : x ≤ 1 := (div_le_one (by positivity)).mpr (by
    have : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1]
    linarith)
  have hSinf_ge : c_tight * (β * η) ≤ purifiedMinEntropy (weakPairOp N η) β := by
    -- Compute `S_∞ = N * log (1 + tanh² x) = (β η) * (log(1 + tanh² x) / (2 x)) ≥ c_tight * β η`!
    have hge_ψ : (N : ℝ) * Real.log (1 + Real.tanh x ^ 2) ≤ purifiedMinEntropy (weakPairOp N η) β := by
      -- Exact formula: `p_+(x) = (1 + tanh² x)^{-1}` is the strictly largest single-pair weight,
      -- so `max_b p_b = p_+(x)^N = (1 + tanh² x)^{-N}`!
      have hmax_le : ∀ α : ℝ, 1 < α →
          (N : ℝ) / (1 - α) * Real.log ((Real.cosh x ^ 2 / Real.cosh (2 * x)) ^ α +
            (Real.sinh x ^ 2 / Real.cosh (2 * x)) ^ α) ≥
          (N : ℝ) * Real.log (1 + Real.tanh x ^ 2) - (N : ℝ) * Real.log 2 / (α - 1) := by
        intro α hα
        set pP := Real.cosh x ^ 2 / Real.cosh (2 * x)
        set pM := Real.sinh x ^ 2 / Real.cosh (2 * x)
        have hpM_le : pM ≤ pP := div_le_div_of_nonneg_right (by
          have : Real.sinh x ≤ Real.cosh x := by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-x)]
          nlinarith [real_sinh_nonneg (by linarith : 0 ≤ x)]) (Real.cosh_pos _).le
        have hsum_le : pP ^ α + pM ^ α ≤ 2 * pP ^ α := by
          have := Real.rpow_le_rpow (by positivity) hpM_le (by linarith : 0 ≤ α); linarith
        have hlog := Real.log_le_log (by positivity) hsum_le
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by positivity) α).ne',
            Real.log_rpow (by positivity)] at hlog
        have hpP_eq : pP = (1 + Real.tanh x ^ 2)⁻¹ := by
          simp only [pP, Real.tanh_eq_sinh_div_cosh]
          have hc : Real.cosh x ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos x).ne'
          have hch : Real.cosh x ^ 2 + Real.sinh x ^ 2 = Real.cosh (2 * x) := by
            rw [Real.cosh_eq, Real.sinh_eq, Real.cosh_eq]
            have he1 : Real.exp x * Real.exp x = Real.exp (2 * x) := by rw [← Real.exp_add]; congr 1; ring
            have he2 : Real.exp (-x) * Real.exp (-x) = Real.exp (-(2 * x)) := by rw [← Real.exp_add]; congr 1; ring
            have he3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
            nlinarith
          field_simp [hc, (Real.cosh_pos (2 * x)).ne']; linarith
        have hlogP : Real.log pP = -Real.log (1 + Real.tanh x ^ 2) := by rw [hpP_eq, Real.log_inv]
        rw [hlogP] at hlog
        have hneg : 1 - α < 0 := by linarith
        have h1 : (N : ℝ) / (1 - α) * (Real.log 2 + α * -Real.log (1 + Real.tanh x ^ 2)) ≤
            (N : ℝ) / (1 - α) * Real.log (pP ^ α + pM ^ α) :=
          mul_le_mul_of_nonpos_left hlog (div_nonpos_of_nonneg_of_nonpos hNpos.le hneg.le)
        have h2 : (N : ℝ) * Real.log (1 + Real.tanh x ^ 2) - (N : ℝ) * Real.log 2 / (α - 1) ≤
            (N : ℝ) / (1 - α) * (Real.log 2 + α * -Real.log (1 + Real.tanh x ^ 2)) := by
          have hpos_a : 0 < α - 1 := by linarith
          have hlog_nn : 0 ≤ Real.log (1 + Real.tanh x ^ 2) := Real.log_nonneg (by nlinarith)
          have hsub : (N : ℝ) / (1 - α) * (Real.log 2 + α * -Real.log (1 + Real.tanh x ^ 2)) -
              ((N : ℝ) * Real.log (1 + Real.tanh x ^ 2) - (N : ℝ) * Real.log 2 / (α - 1)) =
              (N : ℝ) * Real.log (1 + Real.tanh x ^ 2) / (α - 1) := by
            field_simp [hpos_a.ne', show (1 - α) ≠ 0 by linarith]; ring
          linarith [div_nonneg (mul_nonneg hNpos.le hlog_nn) hpos_a.le]
        linarith
      -- Actually `S_∞ ≥ (N * log(1+tanh²x) - N log 2 / (α - 1)) * ((α - 1) / α)` via `S_α ≤ (α / (α - 1)) S_∞`!
      -- Let `α → ∞`!
      have hH := weakPairOp_isHermitian N η
      by_contra hlt; push_neg at hlt
      set δ := (N : ℝ) * Real.log (1 + Real.tanh x ^ 2) - purifiedMinEntropy (weakPairOp N η) β
      have hδ : 0 < δ := sub_pos.mpr hlt
      have hlog_pos : 0 ≤ Real.log (1 + Real.tanh x ^ 2) := Real.log_nonneg (by nlinarith)
      obtain ⟨α, hα_gt⟩ := exists_gt (max 2 (((N : ℝ) * Real.log (1 + Real.tanh x ^ 2) + (N : ℝ) * Real.log 2) / δ))
      have hα2 : 2 < α := (le_max_left _ _).trans_lt hα_gt
      have hα1 : 1 < α := by linarith
      have hsc := purifiedRenyi_le_minEntropy_scaled hH β hα1
      have hfm := weakPair_renyi_formula N hN1 hβ.le hη (by linarith) hα1.ne'
      have hlb := hmax_le α hα1
      rw [← hfm] at hlb
      have hcomp := hlb.trans hsc
      have hmul := mul_le_mul_of_nonneg_left hcomp (by linarith : 0 ≤ α - 1)
      have hcancel : (α - 1) * (α / (α - 1) * purifiedMinEntropy (weakPairOp N η) β) =
          α * purifiedMinEntropy (weakPairOp N η) β := by field_simp [show α - 1 ≠ 0 by linarith]
      rw [hcancel] at hmul
      have hsimp_lhs : (α - 1) * ((N : ℝ) * Real.log (1 + Real.tanh x ^ 2) - (N : ℝ) * Real.log 2 / (α - 1)) =
          α * ((N : ℝ) * Real.log (1 + Real.tanh x ^ 2)) - (N : ℝ) * Real.log (1 + Real.tanh x ^ 2) -
          (N : ℝ) * Real.log 2 := by field_simp [show α - 1 ≠ 0 by linarith]; ring
      rw [hsimp_lhs] at hmul
      have hbig : (N : ℝ) * Real.log (1 + Real.tanh x ^ 2) + (N : ℝ) * Real.log 2 < α * δ := by
        have := (le_max_right _ _).trans_lt hα_gt
        rwa [div_lt_iff₀ hδ] at this
      have hδ_eq : α * δ = α * ((N : ℝ) * Real.log (1 + Real.tanh x ^ 2)) - α * purifiedMinEntropy (weakPairOp N η) β := by
        simp only [δ]; ring
      linarith
    have hg := psi_div_two_x_ge_c_tight hx0 hx1
    have hmul : c_tight * (β * η) ≤ (N : ℝ) * Real.log (1 + Real.tanh x ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_right hg (by linarith : 0 ≤ β * η)
      have h2 : Real.log (1 + Real.tanh x ^ 2) / (2 * x) * (β * η) = (N : ℝ) * Real.log (1 + Real.tanh x ^ 2) := by
        simp only [x]; field_simp [hNpos.ne', (mul_pos hβ hη).ne']; ring
      linarith
    exact hmul.trans hge_ψ
  refine ⟨hN1, hSinf_ge, fun α hα => ?_⟩
  exact hSinf_ge.trans (purifiedMinEntropy_le_renyi (weakPairOp_isHermitian N η) β (by linarith))

/-- **Corollary 3** (`cor:isit_iff`, `cor_iff`):
    For `α > 0`, `IsStrengthControlled α ↔ 1 / 2 ≤ α` (and `IsStrengthControlledInf` holds). -/
theorem cor_iff_ge {α : ℝ} (hα : 1 / 2 ≤ α) : IsStrengthControlled α := by
  refine ⟨by linarith, fun β lam d k => β * ((d : ℝ) ^ (2 * (k / 2)) + 1) * lam, ?_, ?_⟩
  · intro β lam d k hβ hlam _ _; positivity
  · intro n m d k H L β hβ
    exact (cor_area H L hβ).1 α hα

theorem cor_iff_inf : IsStrengthControlledInf := by
  refine ⟨fun β lam _ _ => β * lam, fun β lam _ _ hβ hlam _ _ => mul_nonneg hβ hlam, ?_⟩
  intro n m d k H L β hβ
  exact (cor_area H L hβ).2.2

/-- Exact crossing strength of `weakPairHam N hN η` equals `η` for `η > 0`. -/
lemma weakPairHam_crossingStrength (N : ℕ) (hN : 1 ≤ N) {η : ℝ} (hη : 0 < η) :
    (weakPairHam N hN η).crossingStrength (weakPairLeft N) = η := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [(weakPairHam N hN η).crossingStrength_eq_sum_local (weakPairLeft N)]
  have hall : (weakPairHam N hN η).crossingSet (weakPairLeft N) = Finset.univ := by
    ext j; simp only [LocalHamiltonian.crossingSet, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true, weakPairHam, weakPairSupport]
    refine ⟨⟨⟨j.1, by omega⟩, Finset.mem_inter.mpr ⟨by simp, by simp [weakPairLeft]⟩⟩,
            ⟨⟨N + j.1, by omega⟩, Finset.mem_inter.mpr ⟨by simp, Finset.mem_compl.mpr (by simp [weakPairLeft])⟩⟩⟩
  rw [hall]
  have hterm : ∀ j : Fin N, opNorm ((weakPairHam N hN η).localTerm j) = η / (N : ℝ) := fun j => by
    simp only [weakPairHam, weakPairLocalTerm]
    rw [opNorm_real_smul, abs_of_pos (div_pos hη hNpos)]
    set s : Finset (Fin (2 * N)) := weakPairSupport N j
    have hs_def : s = {⟨j.1, by omega⟩, ⟨N + j.1, by omega⟩} := rfl
    let idx1 : s := ⟨⟨j.1, by omega⟩, by simp [hs_def]⟩
    let idx2 : s := ⟨⟨N + j.1, by omega⟩, by simp [hs_def]⟩
    let X2 : Matrix (SubSpace (fun _ => 2) s) (SubSpace (fun _ => 2) s) ℂ :=
      Matrix.of fun a b => pauliX (a idx1) (b idx1) * pauliX (a idx2) (b idx2)
    let flip : SubSpace (fun _ => 2) s → SubSpace (fun _ => 2) s := fun a v => if a v = 0 then 1 else 0
    have hinv2 : ∀ x : Fin 2, (if (if x = 0 then (1 : Fin 2) else 0) = 0 then 1 else 0) = x :=
      fun x => by fin_cases x <;> simp
    have hne2 : ∀ x y : Fin 2, y ≠ (if x = 0 then 1 else 0) → x ≠ (if y = 0 then 1 else 0) :=
      fun x y h => by fin_cases x <;> fin_cases y <;> simp_all
    have hflip_inv : Function.Involutive flip := fun a => by
      funext v; simp only [flip]; exact hinv2 (a v)
    have hx_val : ∀ x y : Fin 2, pauliX x y = if x = (if y = 0 then 1 else 0) then 1 else 0 :=
      fun x y => by fin_cases x <;> fin_cases y <;> simp [pauliX]
    have hX2_eq : ∀ a b : SubSpace (fun _ => 2) s, X2 a b = if b = flip a then 1 else 0 := fun a b => by
      by_cases hba : b = flip a
      · subst hba
        simp only [X2, Matrix.of_apply, if_true, flip, hx_val, hinv2, mul_one]
      · simp only [if_neg hba, X2, Matrix.of_apply, hx_val]
        have hne : b idx1 ≠ flip a idx1 ∨ b idx2 ≠ flip a idx2 := by
          by_contra hh; push_neg at hh; apply hba; funext ⟨w, hw⟩
          simp only [hs_def, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact hh.1
          · exact hh.2
        rcases hne with h1 | h2
        · rw [if_neg (hne2 (a idx1) (b idx1) h1), zero_mul]
        · rw [if_neg (hne2 (a idx2) (b idx2) h2), mul_zero]
    have hX2_norm : opNorm X2 = 1 := by
      apply le_antisymm
      · refine opNorm_le_of_mulVec X2 zero_le_one fun v => ?_
        rw [one_mul]
        have hsq : ‖Matrix.toEuclideanLin X2 v‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [euclidean_norm_sq, euclidean_norm_sq]
          refine (Equiv.ofBijective flip hflip_inv.bijective).sum_comp _ |>.symm.trans ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          have hmv : Matrix.toEuclideanLin X2 v (flip a) = v a := by
            change ∑ b, X2 (flip a) b * v b = v a
            rw [Finset.sum_eq_single a]
            · rw [hX2_eq (flip a) a, hflip_inv a, if_pos rfl, one_mul]
            · intro b _ hb
              rw [hX2_eq (flip a) b, hflip_inv a, if_neg hb, zero_mul]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          have h1 : (Equiv.ofBijective flip hflip_inv.bijective) a = flip a := rfl
          rw [h1, hmv]
        nlinarith [norm_nonneg (Matrix.toEuclideanLin X2 v), norm_nonneg v]
      · let a0 : SubSpace (fun _ => 2) s := fun _ => 0
        let e0 : EuclideanSpace ℂ (SubSpace (fun _ => 2) s) :=
          WithLp.equiv 2 _ |>.symm (fun a => if a = a0 then 1 else 0)
        have h1 : ‖e0‖ = 1 := by
          have : ‖e0‖ ^ 2 = 1 := by
            rw [euclidean_norm_sq, Finset.sum_eq_single a0] <;> simp [e0]
          nlinarith [norm_nonneg e0]
        have h2 : ‖Matrix.toEuclideanLin X2 e0‖ = 1 := by
          have : ‖Matrix.toEuclideanLin X2 e0‖ ^ 2 = 1 := by
            rw [euclidean_norm_sq, Finset.sum_eq_single (flip a0)]
            · have hmv : Matrix.toEuclideanLin X2 e0 (flip a0) = 1 := by
                simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, WithLp.equiv_symm_pi_apply]
                rw [Finset.sum_eq_single a0]
                · rw [hX2_eq (flip a0) a0, hflip_inv a0, if_pos rfl, one_mul]
                  change (if a0 = a0 then (1 : ℂ) else 0) = 1; simp
                · intro b _ hb
                  rw [hX2_eq (flip a0) b, hflip_inv a0, if_neg hb, zero_mul]
                · intro hc; exact absurd (Finset.mem_univ _) hc
              rw [hmv, Complex.normSq_one]
            · intro a _ ha
              have hmv : Matrix.toEuclideanLin X2 e0 a = 0 := by
                simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, WithLp.equiv_symm_pi_apply]
                rw [Finset.sum_eq_single a0]
                · have hne : a0 ≠ flip a := fun he => ha (by rw [he, hflip_inv a])
                  rw [hX2_eq a a0, if_neg hne, zero_mul]
                · intro b _ hb
                  change X2 a b * (if b = a0 then (1 : ℂ) else 0) = 0
                  rw [if_neg hb, mul_zero]
                · intro hc; exact absurd (Finset.mem_univ _) hc
              rw [hmv, Complex.normSq_zero]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          nlinarith [norm_nonneg (Matrix.toEuclideanLin X2 e0)]
        have hm := opNorm_mulVec_le X2 e0
        rw [h1, h2, mul_one] at hm; exact hm
    have hX2_eq_m : (Matrix.of fun a b : SubSpace (fun _ => 2) s =>
        pauliX (a ⟨⟨j.1, by omega⟩, by simp [s, weakPairSupport]⟩)
               (b ⟨⟨j.1, by omega⟩, by simp [s, weakPairSupport]⟩) *
        pauliX (a ⟨⟨N + j.1, by omega⟩, by simp [s, weakPairSupport]⟩)
               (b ⟨⟨N + j.1, by omega⟩, by simp [s, weakPairSupport]⟩)) = X2 := by
      ext a b; rfl
    rw [hX2_eq_m, hX2_norm, mul_one]
  simp_rw [hterm]
  simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ η hNpos.ne']

/-- **Proposition 3** (`prop:isit_spec_sharp`, `prop_spec_sharp`):
    Rank-one maximally entangled family `H_{Φ,N} = -η · |Φ_N⟩⟨Φ_N|` on `Fin (2^N) × Fin (2^N)`
    proving sharpness of prefactor `1/2` at `α = ∞`. -/
noncomputable def projMaxEnt (dN : ℕ) : Matrix (Fin dN × Fin dN) (Fin dN × Fin dN) ℂ :=
  Matrix.of fun (i, j) (k, l) => if i = j ∧ k = l then ((dN : ℂ)⁻¹) else 0

noncomputable def maxEntOp (dN : ℕ) (η : ℝ) : Matrix (Fin dN × Fin dN) (Fin dN × Fin dN) ℂ :=
  ((-η : ℝ) : ℂ) • projMaxEnt dN

lemma projMaxEnt_isHermitian (dN : ℕ) : (projMaxEnt dN).IsHermitian := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [projMaxEnt, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : i = j ∧ k = l
  · rw [if_pos ⟨h.2, h.1⟩, if_pos h, star_inv₀, Complex.star_def, Complex.conj_natCast]
  · have h' : ¬(k = l ∧ i = j) := fun hk => h ⟨hk.2, hk.1⟩
    rw [if_neg h', if_neg h, star_zero]

lemma projMaxEnt_sq (dN : ℕ) (hdN : 1 ≤ dN) : projMaxEnt dN * projMaxEnt dN = projMaxEnt dN := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [projMaxEnt, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h : i = j ∧ k = l
  · rw [if_pos h]
    calc ∑ a : Fin dN, ∑ b : Fin dN,
            (if i = j ∧ a = b then (dN : ℂ)⁻¹ else 0) * (if a = b ∧ k = l then (dN : ℂ)⁻¹ else 0)
        = ∑ a : Fin dN, ((dN : ℂ)⁻¹ * (dN : ℂ)⁻¹) := Finset.sum_congr rfl fun a _ => by
            rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (fun h' => absurd (Finset.mem_univ _) h')]
            simp [h.1, h.2]
      _ = (dN : ℂ) * ((dN : ℂ)⁻¹ * (dN : ℂ)⁻¹) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (dN : ℂ)⁻¹ := by
            have hne : (dN : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hne]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : i = j
    · have h2 : k ≠ l := fun hk => h ⟨h1, hk⟩; simp [h2]
    · simp [h1]

lemma projMaxEnt_trace (dN : ℕ) (hdN : 1 ≤ dN) : (projMaxEnt dN).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, projMaxEnt, Fintype.sum_prod_type]
  calc ∑ i : Fin dN, ∑ j : Fin dN, (if i = j ∧ i = j then (dN : ℂ)⁻¹ else 0)
      = ∑ _i : Fin dN, (dN : ℂ)⁻¹ := Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd (Finset.mem_univ _) h)]
          simp
    _ = 1 := by
          simp [Finset.sum_const, nsmul_eq_mul]
          exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

lemma projMaxEnt_opNorm (dN : ℕ) (hdN : 1 ≤ dN) : opNorm (projMaxEnt dN) = 1 := by
  haveI : Nonempty (Fin dN) := ⟨⟨0, hdN⟩⟩
  apply le_antisymm
  · refine opNorm_le_of_mulVec _ zero_le_one fun v => ?_
    rw [one_mul]
    set s := ∑ a : Fin dN, v (a, a)
    have hcs : Complex.normSq s ≤ (dN : ℝ) * ∑ p : Fin dN × Fin dN, Complex.normSq (v p) := by
      have h1 : ‖s‖ ≤ ∑ a : Fin dN, ‖v (a, a)‖ := norm_sum_le _ _
      have h2 := Real.sum_mul_le_sqrt_mul_sqrt (s := (Finset.univ : Finset (Fin dN)))
        (fun _ => (1 : ℝ)) (fun a => ‖v (a, a)‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at h2
      have h3 : ∑ a : Fin dN, ‖v (a, a)‖ ^ 2 ≤ ∑ p : Fin dN × Fin dN, Complex.normSq (v p) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_le_sum fun a _ => by
          rw [complex_norm_sq_eq_normSq]
          exact Finset.single_le_sum (f := fun b : Fin dN => Complex.normSq (v (a, b)))
            (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ a)
      rw [← complex_norm_sq_eq_normSq]
      have h4 : ‖s‖ ^ 2 ≤ (dN : ℝ) * ∑ a : Fin dN, ‖v (a, a)‖ ^ 2 := by
        have := h1.trans h2
        have hsq := pow_le_pow_left₀ (norm_nonneg s) this 2
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
        exact hsq
      exact h4.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    have hsq : ‖Matrix.toEuclideanLin (projMaxEnt dN) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [euclidean_norm_sq, euclidean_norm_sq, Fintype.sum_prod_type]
      have hval : ∀ i j : Fin dN, Matrix.toEuclideanLin (projMaxEnt dN) v (i, j) =
          if i = j then (dN : ℂ)⁻¹ * s else 0 := fun i j => by
        change ∑ p : Fin dN × Fin dN, projMaxEnt dN (i, j) p * v p = _
        simp only [projMaxEnt, Matrix.of_apply, Fintype.sum_prod_type]
        by_cases hij : i = j
        · rw [if_pos hij, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_univ _) h)]
          simp [hij]
        · rw [if_neg hij]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp [hij]
      calc ∑ i : Fin dN, ∑ j : Fin dN, Complex.normSq (Matrix.toEuclideanLin (projMaxEnt dN) v (i, j))
          = ∑ i : Fin dN, Complex.normSq ((dN : ℂ)⁻¹ * s) := Finset.sum_congr rfl fun i _ => by
              rw [Finset.sum_eq_single i (fun j _ hj => by rw [hval, if_neg (Ne.symm hj), map_zero])
                (fun h => absurd (Finset.mem_univ _) h), hval, if_pos rfl]
        _ = (dN : ℝ) * (((dN : ℝ) ^ 2)⁻¹ * Complex.normSq s) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Complex.normSq_mul,
                Complex.normSq_inv, Complex.normSq_natCast, sq]
        _ = (dN : ℝ)⁻¹ * Complex.normSq s := by
              have hne : (dN : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp [hne]; ring
        _ ≤ ∑ p : Fin dN × Fin dN, Complex.normSq (v p) := by
              have hne : (0 : ℝ) < (dN : ℝ) := Nat.cast_pos.mpr (by omega)
              calc (dN : ℝ)⁻¹ * Complex.normSq s
                  ≤ (dN : ℝ)⁻¹ * ((dN : ℝ) * ∑ p : Fin dN × Fin dN, Complex.normSq (v p)) :=
                      mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hne.le)
                _ = _ := inv_mul_cancel_left₀ hne.ne' _
    nlinarith [norm_nonneg (Matrix.toEuclideanLin (projMaxEnt dN) v), norm_nonneg v]
  · let v : EuclideanSpace ℂ (Fin dN × Fin dN) :=
      WithLp.equiv 2 _ |>.symm (fun p => if p.1 = p.2 then ((Real.sqrt dN)⁻¹ : ℂ) else 0)
    have hv : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [euclidean_norm_sq, Fintype.sum_prod_type]
        calc ∑ i : Fin dN, ∑ j : Fin dN, Complex.normSq (v (i, j))
            = ∑ _i : Fin dN, (dN : ℝ)⁻¹ := Finset.sum_congr rfl fun i _ => by
                rw [Finset.sum_eq_single i (fun j _ hj => by simp [v, Ne.symm hj]) (fun h => absurd (Finset.mem_univ _) h)]
                simp [v, Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _)]
          _ = 1 := by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (dN : ℝ) ≠ 0)]
      nlinarith [norm_nonneg v]
    have hfix : Matrix.toEuclideanLin (projMaxEnt dN) v = v := by
      ext ⟨i, j⟩
      simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, projMaxEnt, v,
        WithLp.equiv_symm_pi_apply, Fintype.sum_prod_type]
      by_cases hij : i = j
      · rw [if_pos hij]
        calc ∑ a : Fin dN, ∑ b : Fin dN, (if i = j ∧ a = b then (dN : ℂ)⁻¹ else 0) *
                (if a = b then ((Real.sqrt dN)⁻¹ : ℂ) else 0)
            = ∑ _a : Fin dN, (dN : ℂ)⁻¹ * ((Real.sqrt dN)⁻¹ : ℂ) := Finset.sum_congr rfl fun a _ => by
                rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_univ _) h)]
                simp [hij]
          _ = ((Real.sqrt dN)⁻¹ : ℂ) := by
                simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
                  mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (dN : ℂ) ≠ 0)]
      · rw [if_neg hij]
        exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp [hij]
    have hm := opNorm_mulVec_le (projMaxEnt dN) v
    rw [hfix, hv, mul_one] at hm; exact hm

set_option maxHeartbeats 800000 in
/-- **Proposition 3** (`prop:isit_spec_sharp`, `prop_spec_sharp`):
    For `N ≥ 1`, `d_N = 2^N`, `η > 0`, and `H_{Φ,N} = -η · P_Φ`:
    1. `Δ_λ(H_{Φ,N}; L | R) = η`.
    2. At `β · η = 4 · N · log 2`: `S_∞(Ψ_β; L L̄) > (β / 2) · Δ_λ - log 4`.
    3. `S_∞ / ((β / 2) · Δ_λ) → 1` as `N → ∞`. -/
theorem prop_spec_sharp (N : ℕ) (hN : 1 ≤ N) {η : ℝ} (hη : 0 < η) :
    let dN := 2 ^ N
    let H := maxEntOp dN η
    let β := 4 * (N : ℝ) * Real.log 2 / η
    haveI : Nonempty (Fin dN) := ⟨⟨0, by positivity⟩⟩
    deltaLambda H = η ∧
    (β / 2) * deltaLambda H - Real.log 4 < purifiedMinEntropy H β ∧
    1 - 1 / (N : ℝ) < purifiedMinEntropy H β / ((β / 2) * deltaLambda H) := by
  intro dN H β
  haveI : Nonempty (Fin dN) := ⟨⟨0, by positivity⟩⟩
  have hdN2 : 2 ≤ dN := by
    have : 2 ^ 1 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
    simpa [dN] using this
  have hdN1 : 1 ≤ dN := by omega
  have hdN_pos : (0 : ℝ) < (dN : ℝ) := Nat.cast_pos.mpr hdN1
  have hH : H.IsHermitian := by
    change (((-η : ℝ) : ℂ) • projMaxEnt dN).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (projMaxEnt_isHermitian dN).eq]; simp
  -- 1. `Δ_λ(H) = η` via `τ_+ = (I - P_Φ) / (dN^2 - 1)` and `τ_- = P_Φ`!
  have hdl : deltaLambda H = η := by
    apply le_antisymm
    · refine (deltaLambda_le_triple (DecompTriple.trivial hH)).trans ?_
      have hmin_ge : -η ≤ minEig hH := by
        refine Finset.le_inf' _ _ fun i _ => ?_
        have := abs_eig_le_opNorm hH i
        have hop : opNorm H = η := by
          change opNorm (((-η : ℝ) : ℂ) • projMaxEnt dN) = η
          rw [opNorm_real_smul, abs_neg, abs_of_pos hη, projMaxEnt_opNorm dN hdN1, mul_one]
        linarith [neg_abs_le (hH.eigenvalues i)]
      have hmax_le : maxEig hH ≤ 0 := by
        refine Finset.sup'_le _ _ fun i _ => ?_
        -- `P_Φ` is PSD, so `-η P_Φ` is NSD, hence every eigenvalue is `≤ 0`!
        let v := hH.eigenvectorBasis i
        have hpsd : (projMaxEnt dN).PosSemidef := by
          rw [show projMaxEnt dN = (projMaxEnt dN)ᴴ * projMaxEnt dN by rw [(projMaxEnt_isHermitian dN).eq, projMaxEnt_sq dN hdN1]]
          exact Matrix.posSemidef_conjTranspose_mul_self _
        have hq := Complex.le_def.mp (hpsd.2 (v : Fin dN × Fin dN → ℂ))
        have hev : (star (v : Fin dN × Fin dN → ℂ) ⬝ᵥ H.mulVec (v : Fin dN × Fin dN → ℂ)).re =
            hH.eigenvalues i := by
          have hmv : H.mulVec (v : Fin dN × Fin dN → ℂ) =
              (hH.eigenvalues i : ℂ) • (v : Fin dN × Fin dN → ℂ) := hH.mulVec_eigenvectorBasis i
          rw [hmv, dotProduct_smul, smul_eq_mul]
          have hnorm : star (v : Fin dN × Fin dN → ℂ) ⬝ᵥ (v : Fin dN × Fin dN → ℂ) = 1 := by
            have := hH.eigenvectorBasis.orthonormal.1 i
            have hns : ‖v‖ ^ 2 = 1 := by rw [this, one_pow]
            rw [← euclidean_inner_self_re, EuclideanSpace.inner_eq_star_dotProduct] at hns
            apply Complex.ext
            · exact hns
            · have hi := inner_self_im (𝕜 := ℂ) v
              rw [EuclideanSpace.inner_eq_star_dotProduct] at hi
              exact hi
          rw [hnorm, mul_one, Complex.ofReal_re]
        have hneg : (star (v : Fin dN × Fin dN → ℂ) ⬝ᵥ H.mulVec (v : Fin dN × Fin dN → ℂ)).re =
            -η * (star (v : Fin dN × Fin dN → ℂ) ⬝ᵥ (projMaxEnt dN).mulVec (v : Fin dN × Fin dN → ℂ)).re := by
          change (star (v : Fin dN × Fin dN → ℂ) ⬝ᵥ (((-η : ℝ) : ℂ) • projMaxEnt dN).mulVec (v : Fin dN × Fin dN → ℂ)).re = _
          have hsm_mv : (((-η : ℝ) : ℂ) • projMaxEnt dN).mulVec (v : Fin dN × Fin dN → ℂ) =
              ((-η : ℝ) : ℂ) • (projMaxEnt dN).mulVec (v : Fin dN × Fin dN → ℂ) := by
            ext p; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
          rw [hsm_mv, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
        have hq0 : 0 ≤ (star (v : Fin dN × Fin dN → ℂ) ⬝ᵥ (projMaxEnt dN).mulVec (v : Fin dN × Fin dN → ℂ)).re := by
          simpa using hq.1
        nlinarith [hq0, hη]
      unfold spectralWidth; linarith
    · refine le_csInf (deltaLambda_nonempty hH) ?_
      rintro _ ⟨T, rfl⟩
      let τm := projMaxEnt dN
      let τp : Matrix (Fin dN × Fin dN) (Fin dN × Fin dN) ℂ :=
        ((((dN : ℝ) ^ 2 - 1)⁻¹ : ℝ) : ℂ) • (1 - projMaxEnt dN)
      have hden_pos : (0 : ℝ) < (dN : ℝ) ^ 2 - 1 := by
        have : (2 : ℝ) ≤ (dN : ℝ) := by exact_mod_cast hdN2
        nlinarith
      have hτm_psd : τm.PosSemidef := by
        rw [show τm = (projMaxEnt dN)ᴴ * projMaxEnt dN by rw [(projMaxEnt_isHermitian dN).eq, projMaxEnt_sq dN hdN1]]
        exact Matrix.posSemidef_conjTranspose_mul_self _
      have hτp_psd : τp.PosSemidef := by
        have h1P : (1 - projMaxEnt dN).PosSemidef := by
          have hsq : 1 - projMaxEnt dN = (1 - projMaxEnt dN)ᴴ * (1 - projMaxEnt dN) := by
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (projMaxEnt_isHermitian dN).eq,
              sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, projMaxEnt_sq dN hdN1]
            abel
          rw [hsq]; exact Matrix.posSemidef_conjTranspose_mul_self _
        exact posSemidef_smul_real_nonneg h1P (inv_nonneg.mpr hden_pos.le)
      have hτm_tr : τm.trace = 1 := projMaxEnt_trace dN hdN1
      have hτp_tr : τp.trace = 1 := by
        have htr1 : (1 : Matrix (Fin dN × Fin dN) (Fin dN × Fin dN) ℂ).trace = (dN : ℂ) ^ 2 := by
          simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, sq]
        simp only [τp, Matrix.trace_smul, Matrix.trace_sub, htr1, projMaxEnt_trace dN hdN1, smul_eq_mul]
        have : (((dN : ℝ) ^ 2 - 1)⁻¹ : ℝ) * ((dN : ℝ) ^ 2 - 1) = 1 := inv_mul_cancel₀ hden_pos.ne'
        exact_mod_cast this
      have hmarg_L : ∀ i j : Fin dN, ∑ k : Fin dN, (τp - τm) (i, k) (j, k) = 0 := fun i j => by
        have hmP : ∑ k : Fin dN, projMaxEnt dN (i, k) (j, k) = if i = j then (dN : ℂ)⁻¹ else 0 := by
          by_cases hij : i = j
          · subst hij; rw [if_pos rfl, Finset.sum_eq_single i (fun k _ hk => by simp [projMaxEnt, Ne.symm hk])
              (fun h => absurd (Finset.mem_univ _) h)]; simp [projMaxEnt]
          · rw [if_neg hij]
            exact Finset.sum_eq_zero fun k _ => by
              simp only [projMaxEnt, Matrix.of_apply, ite_eq_right_iff]
              rintro ⟨h1, h2⟩; exact False.elim (hij (h1.trans h2.symm))
        have hm1 : ∑ k : Fin dN, (1 : Matrix (Fin dN × Fin dN) (Fin dN × Fin dN) ℂ) (i, k) (j, k) =
            if i = j then (dN : ℂ) else 0 := by
          by_cases hij : i = j
          · subst hij; simp [Matrix.one_apply, Prod.ext_iff, Finset.sum_const]
          · simp [Matrix.one_apply, Prod.ext_iff, hij]
        simp only [τp, τm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_sub_distrib, ← Finset.mul_sum, hm1, hmP]
        by_cases hij : i = j
        · simp only [if_pos hij]
          have h1 : (dN : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h2 : (dN : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hden_pos.ne'
          push_cast; field_simp [h1, h2]; ring
        · simp [hij]
      have hmarg_R : ∀ i j : Fin dN, ∑ k : Fin dN, (τp - τm) (k, i) (k, j) = 0 := fun i j => by
        have hmP : ∑ k : Fin dN, projMaxEnt dN (k, i) (k, j) = if i = j then (dN : ℂ)⁻¹ else 0 := by
          by_cases hij : i = j
          · subst hij; rw [if_pos rfl, Finset.sum_eq_single i (fun k _ hk => by simp [projMaxEnt, hk])
              (fun h => absurd (Finset.mem_univ _) h)]; simp [projMaxEnt]
          · rw [if_neg hij]
            exact Finset.sum_eq_zero fun k _ => by
              simp only [projMaxEnt, Matrix.of_apply, ite_eq_right_iff]
              rintro ⟨h1, h2⟩; exact False.elim (hij (h1.symm.trans h2))
        have hm1 : ∑ k : Fin dN, (1 : Matrix (Fin dN × Fin dN) (Fin dN × Fin dN) ℂ) (k, i) (k, j) =
            if i = j then (dN : ℂ) else 0 := by
          by_cases hij : i = j
          · subst hij; simp [Matrix.one_apply, Prod.ext_iff, Finset.sum_const]
          · simp [Matrix.one_apply, Prod.ext_iff, hij]
        simp only [τp, τm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_sub_distrib, ← Finset.mul_sum, hm1, hmP]
        by_cases hij : i = j
        · simp only [if_pos hij]
          have h1 : (dN : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h2 : (dN : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hden_pos.ne'
          push_cast; field_simp [h1, h2]; ring
        · simp [hij]
      have hK0_zero : ((τp - τm) * decoupledOp T.KL T.KR).trace = 0 := by
        rw [decoupledOp, mul_add, Matrix.trace_add]
        have h1 : ((τp - τm) * (T.KL ⊗ₖ (1 : Matrix (Fin dN) (Fin dN) ℂ))).trace = 0 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
            Fintype.sum_prod_type, Matrix.one_apply]
          calc ∑ i : Fin dN, ∑ j : Fin dN, ∑ a : Fin dN, ∑ b : Fin dN,
                  (τp - τm) (i, j) (a, b) * (T.KL a i * if b = j then 1 else 0)
              = ∑ i : Fin dN, ∑ j : Fin dN, ∑ a : Fin dN, (τp - τm) (i, j) (a, j) * T.KL a i :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun a _ => by
                    rw [Finset.sum_eq_single j
                      (fun b _ hb => by rw [if_neg hb, mul_zero, mul_zero])
                      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one]
            _ = ∑ i : Fin dN, ∑ a : Fin dN, T.KL a i * ∑ j : Fin dN, (τp - τm) (i, j) (a, j) :=
                Finset.sum_congr rfl fun i _ => by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun a _ => by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
            _ = 0 := by simp only [hmarg_L, mul_zero, Finset.sum_const_zero]
        have h2 : ((τp - τm) * ((1 : Matrix (Fin dN) (Fin dN) ℂ) ⊗ₖ T.KR)).trace = 0 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
            Fintype.sum_prod_type, Matrix.one_apply]
          calc ∑ i : Fin dN, ∑ j : Fin dN, ∑ a : Fin dN, ∑ b : Fin dN,
                  (τp - τm) (i, j) (a, b) * ((if a = i then 1 else 0) * T.KR b j)
              = ∑ i : Fin dN, ∑ j : Fin dN, ∑ b : Fin dN, (τp - τm) (i, j) (i, b) * T.KR b j :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun b _ => by
                    rw [Finset.sum_eq_single i
                      (fun a _ ha => by rw [if_neg ha, zero_mul, mul_zero])
                      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, one_mul]
            _ = ∑ j : Fin dN, ∑ b : Fin dN, T.KR b j * ∑ i : Fin dN, (τp - τm) (i, j) (i, b) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun b _ => by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
            _ = 0 := by simp only [hmarg_R, mul_zero, Finset.sum_const_zero]
        rw [h1, h2, add_zero]
      have hH_tr : ((τp - τm) * H).trace.re = η := by
        have hP_τp : τp * projMaxEnt dN = 0 := by
          simp only [τp, Matrix.smul_mul, sub_mul, Matrix.one_mul, projMaxEnt_sq dN hdN1, sub_self, smul_zero]
        have hP_τm : τm * projMaxEnt dN = projMaxEnt dN := projMaxEnt_sq dN hdN1
        rw [show H = ((-η : ℝ) : ℂ) • projMaxEnt dN from rfl, Matrix.mul_smul, sub_mul,
          hP_τp, hP_τm, zero_sub, smul_neg, Matrix.trace_neg, Matrix.trace_smul,
          projMaxEnt_trace dN hdN1]
        simp [smul_eq_mul]
      have hW_eq : (τp * T.W).trace.re - (τm * T.W).trace.re = η := by
        have heq : T.W = H - decoupledOp T.KL T.KR := eq_sub_of_add_eq' T.eq_sum
        rw [heq, ← Complex.sub_re, ← Matrix.trace_sub, ← sub_mul, mul_sub, Matrix.trace_sub,
          hK0_zero, sub_zero, hH_tr]
      unfold spectralWidth
      linarith [trace_posSemidef_mul_le_maxEig hτp_psd hτp_tr T.hW,
                minEig_le_trace_posSemidef_mul hτm_psd hτm_tr T.hW]
  -- 2. Exact `A_β = I + (x - 1) P_Φ`, `Z_β = x² + d_N² - 1`, and `p_1 = (d_N² + x - 1)² / (d_N² (x² + d_N² - 1))`!
  set x := Real.exp (β * η / 2)
  have hβ_eta : β * η = 4 * (N : ℝ) * Real.log 2 := by simp [β]; field_simp [hη.ne']
  have hx_eq : x = (dN : ℝ) ^ 2 := by
    simp only [x, hβ_eta]
    rw [show 4 * (N : ℝ) * Real.log 2 / 2 = (2 * N : ℕ) * Real.log 2 by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp [dN, two_mul, pow_add, sq]
  have hA_eq : A_beta H β = 1 + ((x - 1 : ℝ) : ℂ) • projMaxEnt dN := by
    have hpow : ∀ k : ℕ, (((β * η / 2 : ℝ) : ℂ) • projMaxEnt dN) ^ (k + 1) =
        (((β * η / 2 : ℝ) : ℂ) ^ (k + 1)) • projMaxEnt dN := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, projMaxEnt_sq dN hdN1]
        congr 1
    letI : SeminormedRing (Matrix (Fin dN × Fin dN) (Fin dN × Fin dN) ℂ) := Matrix.linftyOpSemiNormedRing
    letI : NormedRing (Matrix (Fin dN × Fin dN) (Fin dN × Fin dN) ℂ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℂ (Matrix (Fin dN × Fin dN) (Fin dN × Fin dN) ℂ) := Matrix.linftyOpNormedAlgebra
    have hser := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (((β * η / 2 : ℝ) : ℂ) • projMaxEnt dN)
    have hsc := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((β * η / 2 : ℝ) : ℂ)).smul_const (projMaxEnt dN)
    unfold A_beta boltzmannOp
    rw [show (-(β / 2 : ℝ) : ℂ) • H = ((β * η / 2 : ℝ) : ℂ) • projMaxEnt dN by
      simp only [H, maxEntOp, smul_smul]; congr 1; push_cast; ring]
    have hdiff : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) •
        ((((β * η / 2 : ℝ) : ℂ) • projMaxEnt dN) ^ k - ((β * η / 2 : ℝ) : ℂ) ^ k • projMaxEnt dN))
        (1 - projMaxEnt dN) := by
      refine (hasSum_ite_eq 0 (1 - projMaxEnt dN)).congr_fun fun k => ?_
      cases k with
      | zero => simp
      | succ k => rw [hpow k, sub_self, smul_zero, if_neg (Nat.succ_ne_zero k)]
    have htot := hdiff.add hsc
    have hcomb : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (((β * η / 2 : ℝ) : ℂ) • projMaxEnt dN) ^ k)
        (1 - projMaxEnt dN + NormedSpace.exp ℂ ((β * η / 2 : ℝ) : ℂ) • projMaxEnt dN) := by
      refine htot.congr_fun fun k => ?_
      rw [smul_sub, smul_smul, smul_eq_mul]
      abel
    rw [hser.unique hcomb, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, x]
    push_cast; ring
  have hZ_eq : Z_beta H β = x ^ 2 + (dN : ℝ) ^ 2 - 1 := by
    rw [← hsNorm_A_beta_sq hH β, hA_eq]
    rw [hsNorm_sq_eq_trace_re, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, (projMaxEnt_isHermitian dN).eq, add_mul, mul_add, mul_add,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      projMaxEnt_sq dN hdN1, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, projMaxEnt_trace dN hdN1]
    simp only [Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, Complex.star_def,
      Complex.conj_ofReal, smul_eq_mul, mul_one, Complex.add_re, Complex.natCast_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    push_cast; ring
  -- Compute exact `maxEig (purifiedMarginalLL H β) = (dN^2 + x - 1)^2 / (dN^2 * (x^2 + dN^2 - 1))`!
  have hSinf_gt : (β / 2) * η - Real.log 4 < purifiedMinEntropy H β := by
    have hC_val : bipartiteRearrange (A_beta H β) =
        ((dN : ℂ) + ((x - 1 : ℝ) : ℂ) / (dN : ℂ)) • projMaxEnt dN +
        (((x - 1 : ℝ) : ℂ) / (dN : ℂ)) • (1 - projMaxEnt dN) := by
      ext ⟨iL, jL⟩ ⟨iR, jR⟩
      simp only [bipartiteRearrange, hA_eq, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, projMaxEnt, Matrix.of_apply, Prod.ext_iff]
      have hdne : (dN : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      by_cases hP : iL = jL ∧ iR = jR <;> by_cases hQ : iL = iR ∧ jL = jR
      · simp only [hP, hQ, if_true, if_false]; field_simp [hdne]; ring
      · have hne1 : jL ≠ jR := fun h => hQ ⟨by rw [hP.1, h, hP.2], h⟩
        simp only [hP, hQ, hne1, if_true, if_false]; field_simp [hdne]; ring
      · have hne2 : iR ≠ jR := fun h => hP ⟨by rw [hQ.1, h, hQ.2], h⟩
        simp only [hP, hQ, hne2, if_true, if_false]; field_simp [hdne]
      · simp only [hP, hQ, if_true, if_false]; ring
    set s1 := (dN : ℝ) + (x - 1) / (dN : ℝ)
    set s2 := (x - 1) / (dN : ℝ)
    have hCC : bipartiteRearrange (A_beta H β) * (bipartiteRearrange (A_beta H β))ᴴ =
        ((s1 ^ 2 : ℝ) : ℂ) • projMaxEnt dN + ((s2 ^ 2 : ℝ) : ℂ) • (1 - projMaxEnt dN) := by
      rw [hC_val, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (projMaxEnt_isHermitian dN).eq]
      have hP := projMaxEnt_sq dN hdN1
      have hQ : (1 - projMaxEnt dN) * (1 - projMaxEnt dN) = 1 - projMaxEnt dN := by
        rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP]; abel
      have hPQ : projMaxEnt dN * (1 - projMaxEnt dN) = 0 := by rw [mul_sub, Matrix.mul_one, hP, sub_self]
      have hQP : (1 - projMaxEnt dN) * projMaxEnt dN = 0 := by rw [sub_mul, Matrix.one_mul, hP, sub_self]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP, hQ, hPQ, hQP,
        smul_zero, add_zero, zero_add]
      congr 1 <;> (congr 1; simp [s1, s2, Complex.star_def, Complex.conj_ofReal]; ring)
    have hρ_max : maxEig (purifiedMarginalLL_isHermitian H β) ≤ s1 ^ 2 / Z_beta H β := by
      refine Finset.sup'_le _ _ fun i _ => ?_
      set v := (purifiedMarginalLL_isHermitian H β).eigenvectorBasis i
      have hv_norm : (star (v : Fin dN × Fin dN → ℂ) ⬝ᵥ (v : Fin dN × Fin dN → ℂ)).re = 1 := by
        have := (purifiedMarginalLL_isHermitian H β).eigenvectorBasis.orthonormal.1 i
        have hns : ‖v‖ ^ 2 = 1 := by rw [this, one_pow]
        rwa [← euclidean_inner_self_re, EuclideanSpace.inner_eq_star_dotProduct] at hns
      have hev : (purifiedMarginalLL_isHermitian H β).eigenvalues i =
          (star (v : Fin dN × Fin dN → ℂ) ⬝ᵥ (purifiedMarginalLL H β).mulVec (v : Fin dN × Fin dN → ℂ)).re := by
        have hmv : (purifiedMarginalLL H β).mulVec (v : Fin dN × Fin dN → ℂ) =
            ((purifiedMarginalLL_isHermitian H β).eigenvalues i : ℂ) • (v : Fin dN × Fin dN → ℂ) :=
          (purifiedMarginalLL_isHermitian H β).mulVec_eigenvectorBasis i
        rw [hmv, dotProduct_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hv_norm, mul_one]
      rw [hev, purifiedMarginalLL, hCC]
      have hs2_le : s2 ^ 2 ≤ s1 ^ 2 := by
        have hd1 : (2 : ℝ) ≤ (dN : ℝ) := by exact_mod_cast hdN2
        have hx1' : 1 ≤ x := by rw [hx_eq]; nlinarith
        have hs2_nn : 0 ≤ s2 := div_nonneg (sub_nonneg.mpr hx1') hdN_pos.le
        have hle : s2 ≤ s1 := by change s2 ≤ (dN : ℝ) + s2; linarith
        nlinarith [hs2_nn, hle]
      have hP_nn : 0 ≤ (star (v : Fin dN × Fin dN → ℂ) ⬝ᵥ (projMaxEnt dN).mulVec (v : Fin dN × Fin dN → ℂ)).re := by
        have hpsd : (projMaxEnt dN).PosSemidef := by
          rw [show projMaxEnt dN = (projMaxEnt dN)ᴴ * projMaxEnt dN by rw [(projMaxEnt_isHermitian dN).eq, projMaxEnt_sq dN hdN1]]
          exact Matrix.posSemidef_conjTranspose_mul_self _
        simpa using (Complex.le_def.mp (hpsd.2 _)).1
      have hQ_nn : 0 ≤ (star (v : Fin dN × Fin dN → ℂ) ⬝ᵥ (1 - projMaxEnt dN).mulVec (v : Fin dN × Fin dN → ℂ)).re := by
        have hpsd : (1 - projMaxEnt dN).PosSemidef := by
          have hsq : 1 - projMaxEnt dN = (1 - projMaxEnt dN)ᴴ * (1 - projMaxEnt dN) := by
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (projMaxEnt_isHermitian dN).eq,
              sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, projMaxEnt_sq dN hdN1]; abel
          rw [hsq]; exact Matrix.posSemidef_conjTranspose_mul_self _
        simpa using (Complex.le_def.mp (hpsd.2 _)).1
      have hsumPQ : (star (v : Fin dN × Fin dN → ℂ) ⬝ᵥ (projMaxEnt dN).mulVec (v : Fin dN × Fin dN → ℂ)).re +
          (star (v : Fin dN × Fin dN → ℂ) ⬝ᵥ (1 - projMaxEnt dN).mulVec (v : Fin dN × Fin dN → ℂ)).re = 1 := by
        rw [← Complex.add_re, ← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec, hv_norm]
      have hq_val : (star (v : Fin dN × Fin dN → ℂ) ⬝ᵥ (((Z_beta H β : ℂ)⁻¹) •
          (((s1 ^ 2 : ℝ) : ℂ) • projMaxEnt dN + ((s2 ^ 2 : ℝ) : ℂ) • (1 - projMaxEnt dN))).mulVec
          (v : Fin dN × Fin dN → ℂ)).re =
          (Z_beta H β)⁻¹ * (s1 ^ 2 * (star (v : Fin dN × Fin dN → ℂ) ⬝ᵥ (projMaxEnt dN).mulVec (v : Fin dN × Fin dN → ℂ)).re +
            s2 ^ 2 * (star (v : Fin dN × Fin dN → ℂ) ⬝ᵥ (1 - projMaxEnt dN).mulVec (v : Fin dN × Fin dN → ℂ)).re) := by
        have hsm : ∀ (c : ℝ) (M : Matrix (Fin dN × Fin dN) (Fin dN × Fin dN) ℂ),
            ((c : ℂ) • M).mulVec (v : Fin dN × Fin dN → ℂ) = (c : ℂ) • M.mulVec (v : Fin dN × Fin dN → ℂ) :=
          fun c M => by ext p; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
        have hinv : ((Z_beta H β : ℂ)⁻¹) = (((Z_beta H β)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [hinv, hsm, dotProduct_smul, smul_eq_mul, Matrix.add_mulVec, hsm, hsm,
          dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.add_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hq_val, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr (Z_beta_pos hH β).le)
    have hp1_lt : s1 ^ 2 / Z_beta H β < 4 * Real.exp (-(β * η / 2)) := by
      rw [hZ_eq, hx_eq, show Real.exp (-(β * η / 2)) = x⁻¹ by rw [Real.exp_neg], hx_eq]
      simp only [s1, hx_eq]
      have hd1 : (2 : ℝ) ≤ (dN : ℝ) := by exact_mod_cast hdN2
      have hden_p : 0 < ((dN : ℝ) ^ 2) ^ 2 + (dN : ℝ) ^ 2 - 1 := by nlinarith
      rw [div_lt_iff₀ hden_p]
      have hnum : ((dN : ℝ) + ((dN : ℝ) ^ 2 - 1) / (dN : ℝ)) ^ 2 = (2 * (dN : ℝ) ^ 2 - 1) ^ 2 / (dN : ℝ) ^ 2 := by
        field_simp [hdN_pos.ne']; ring
      rw [hnum, div_lt_iff₀ (by positivity)]
      have hsimp : 4 * ((dN : ℝ) ^ 2)⁻¹ * (((dN : ℝ) ^ 2) ^ 2 + (dN : ℝ) ^ 2 - 1) * (dN : ℝ) ^ 2 =
          4 * (((dN : ℝ) ^ 2) ^ 2 + (dN : ℝ) ^ 2 - 1) := by
        field_simp [hdN_pos.ne']
      rw [hsimp]; nlinarith
    unfold purifiedMinEntropy minEntropy
    have hmax_pos : 0 < maxEig (purifiedMarginalLL_isHermitian H β) := by
      by_contra h; push_neg at h
      have hz : ∑ i : Fin dN × Fin dN, (purifiedMarginalLL_isHermitian H β).eigenvalues i ≤ 0 :=
        Finset.sum_nonpos fun i _ => (Finset.le_sup' _ (Finset.mem_univ i)).trans h
      linarith [purifiedMarginalLL_eigs_sum hH β]
    have hlog := Real.log_lt_log hmax_pos (hρ_max.trans_lt hp1_lt)
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
    change -Real.log (maxEig (purifiedMarginalLL_isHermitian H β)) > _
    linarith
  have hratio : 1 - 1 / (N : ℝ) < purifiedMinEntropy H β / ((β / 2) * deltaLambda H) := by
    rw [hdl]
    have hbh : (β / 2) * η = 2 * (N : ℝ) * Real.log 2 := by linarith
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hpos : 0 < (β / 2) * η := by rw [hbh]; positivity
    rw [lt_div_iff₀ hpos]
    calc (1 - 1 / (N : ℝ)) * ((β / 2) * η)
        = (β / 2) * η - Real.log 4 := by
            rw [hbh, hlog4]; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (N : ℝ) ≠ 0)]; ring
      _ < purifiedMinEntropy H β := hSinf_gt
  exact ⟨hdl, hdl ▸ hSinf_gt, hratio⟩

/-- Reindexing a bipartite Hamiltonian preserves `purifiedRenyi`. -/
lemma purifiedRenyi_reindex {IL1 IR1 IL2 IR2 : Type*}
    [Fintype IL1] [DecidableEq IL1] [Fintype IR1] [DecidableEq IR1]
    [Fintype IL2] [DecidableEq IL2] [Fintype IR2] [DecidableEq IR2]
    (eL : IL1 ≃ IL2) (eR : IR1 ≃ IR2)
    {H : Matrix (IL1 × IR1) (IL1 × IR1) ℂ} (_hH : H.IsHermitian) (β α : ℝ) :
    purifiedRenyi (Matrix.reindex (eL.prodCongr eR) (eL.prodCongr eR) H) β α =
      purifiedRenyi H β α := by
  let e : (IL1 × IR1) ≃ (IL2 × IR2) := eL.prodCongr eR
  let eLL : (IL1 × IL1) ≃ (IL2 × IL2) := eL.prodCongr eL
  let φ : Matrix (IL1 × IR1) (IL1 × IR1) ℂ →ₗ[ℂ] Matrix (IL2 × IR2) (IL2 × IR2) ℂ :=
    { toFun := Matrix.reindex e e
      map_add' := fun A B => by ext p q; simp
      map_smul' := fun c A => by ext p q; simp }
  have hcont : Continuous φ := by
    refine continuous_pi fun p => continuous_pi fun q => ?_
    exact (continuous_apply (e.symm q)).comp (continuous_apply (e.symm p))
  have hφ1 : φ 1 = 1 := by
    ext p q; simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.one_apply]
    by_cases h : p = q
    · subst h; simp
    · simp [h, show e.symm p ≠ e.symm q from fun he => h (e.symm.injective he)]
  have hφm : ∀ A B, φ (A * B) = φ A * φ B := fun A B => by
    change Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B
    exact (Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm).symm
  have hA : A_beta (Matrix.reindex e e H) β = Matrix.reindex e e (A_beta H β) := by
    unfold A_beta boltzmannOp
    have hsm : (-(β / 2 : ℝ) : ℂ) • Matrix.reindex e e H = φ ((-(β / 2 : ℝ) : ℂ) • H) := by ext p q; simp [φ]
    change NormedSpace.exp ℂ ((-(β / 2 : ℝ) : ℂ) • Matrix.reindex e e H) = φ (NormedSpace.exp ℂ ((-(β / 2 : ℝ) : ℂ) • H))
    rw [hsm, map_exp_matrix φ hφ1 hφm]
  have hZ : Z_beta (Matrix.reindex e e H) β = Z_beta H β := by
    unfold Z_beta boltzmannOp
    have hsm : (-(β : ℂ)) • Matrix.reindex e e H = φ ((-(β : ℂ)) • H) := by ext p q; simp [φ]
    have hexp : NormedSpace.exp ℂ ((-(β : ℂ)) • Matrix.reindex e e H) =
        φ (NormedSpace.exp ℂ ((-(β : ℂ)) • H)) := by rw [hsm, map_exp_matrix φ hφ1 hφm]
    rw [hexp]; congr 1
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    exact e.symm.sum_comp (fun p => NormedSpace.exp ℂ ((-(β : ℂ)) • H) p p)
  have hρ : purifiedMarginalLL (Matrix.reindex e e H) β =
      Matrix.reindex eLL eLL (purifiedMarginalLL H β) := by
    unfold purifiedMarginalLL; rw [hZ, hA]
    ext ⟨iL, jL⟩ ⟨iR, jR⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
      bipartiteRearrange, Matrix.reindex_apply, Matrix.submatrix_apply, e, eLL]
    congr 1
    exact (eR.prodCongr eR).symm.sum_comp (fun q =>
      A_beta H β (eL.symm iL, q.1) (eL.symm jL, q.2) *
        star (A_beta H β (eL.symm iR, q.1) (eL.symm jR, q.2)))
  -- Same charpoly => same eigenvalue multiset!
  have hchar : (purifiedMarginalLL (Matrix.reindex e e H) β).charpoly =
      (purifiedMarginalLL H β).charpoly := by
    rw [hρ, Matrix.charpoly_reindex]
  have h1 := hermitian_charpoly_eq (purifiedMarginalLL_isHermitian (Matrix.reindex e e H) β)
  have h2 := hermitian_charpoly_eq (purifiedMarginalLL_isHermitian H β)
  rw [h1, h2] at hchar
  have hroots := congrArg Polynomial.roots hchar
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _),
      Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)] at hroots
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hroots
  have hms : Multiset.map (purifiedMarginalLL_isHermitian (Matrix.reindex e e H) β).eigenvalues Finset.univ.val =
      Multiset.map (purifiedMarginalLL_isHermitian H β).eigenvalues Finset.univ.val := by
    have hre := congrArg (Multiset.map Complex.re) hroots
    simpa only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] using hre
  unfold purifiedRenyi renyiEntropy
  split_ifs with hα1
  · have hm := congrArg (fun ms : Multiset ℝ => (ms.map fun r => if r = 0 then 0 else r * Real.log r).sum) hms
    simp only [Multiset.map_map, Function.comp_def] at hm
    simpa only [Finset.sum_eq_multiset_sum] using congrArg Neg.neg hm
  · have hm := congrArg (fun ms : Multiset ℝ => (ms.map fun r => r ^ α).sum) hms
    simp only [Multiset.map_map, Function.comp_def] at hm
    have hs : ∑ i, ((purifiedMarginalLL_isHermitian (Matrix.reindex e e H) β).eigenvalues i) ^ α =
        ∑ i, ((purifiedMarginalLL_isHermitian H β).eigenvalues i) ^ α := by
      simpa only [Finset.sum_eq_multiset_sum] using hm
    rw [hs]

/-- Exact equivalence between `(weakPairHam N hN η).bipartOp (weakPairLeft N)` and `weakPairOp N η`. -/
lemma weakPairHam_bipartOp_eq_reindex (N : ℕ) (hN : 1 ≤ N) (η : ℝ) :
    let eL : Qubits N ≃ SubSpace (weakPairHam N hN η).siteDim (weakPairLeft N) :=
      { toFun := fun f v => f ⟨v.1.1, by simpa [weakPairLeft] using (Finset.mem_filter.mp v.2).2⟩
        invFun := fun g j => g ⟨⟨j.1, by omega⟩, by simp [weakPairLeft]⟩
        left_inv := fun f => by funext j; rfl
        right_inv := fun g => by funext ⟨⟨v, hv⟩, hvL⟩; rfl }
    let eR : Qubits N ≃ SubSpace (weakPairHam N hN η).siteDim (weakPairLeft N)ᶜ :=
      { toFun := fun f v => f ⟨v.1.1 - N, by
          have : ¬v.1.1 < N := by simpa [weakPairLeft] using Finset.mem_compl.mp v.2
          omega⟩
        invFun := fun g j => g ⟨⟨N + j.1, by omega⟩, Finset.mem_compl.mpr (by simp [weakPairLeft])⟩
        left_inv := fun f => by funext j; simp
        right_inv := fun g => by
          funext ⟨⟨v, hv⟩, hvR⟩
          have : ¬v < N := by simpa [weakPairLeft] using Finset.mem_compl.mp hvR
          have heq : (⟨⟨N + (v - N), by omega⟩, Finset.mem_compl.mpr (by simp [weakPairLeft])⟩ : ↥(weakPairLeft N)ᶜ) =
              ⟨⟨v, hv⟩, hvR⟩ := Subtype.ext (Fin.ext (by dsimp only; omega))
          change g ⟨⟨N + (v - N), by omega⟩, Finset.mem_compl.mpr (by simp [weakPairLeft])⟩ = g ⟨⟨v, hv⟩, hvR⟩
          rw [heq] }
    (weakPairHam N hN η).bipartOp (weakPairLeft N) =
      Matrix.reindex (eL.prodCongr eR) (eL.prodCongr eR) (weakPairOp N η) := by
  intro eL eR
  ext ⟨aL, aR⟩ ⟨bL, bR⟩
  simp only [LocalHamiltonian.bipartOp, LocalHamiltonian.fullOp, LocalHamiltonian.term,
    embedLocal, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply,
    weakPairOp, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [weakPairHam, weakPairSupport, weakPairLocalTerm, Matrix.of_apply, pairXX,
    Matrix.kroneckerMap_apply, splitSpaceEquiv_symm_apply]
  have hiff : (∀ v : Fin (2 * N),
      v ∉ ({⟨j.1, by omega⟩, ⟨N + j.1, by omega⟩} : Finset (Fin (2 * N))) →
        (if h : v ∈ weakPairLeft N then aL ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin 2) =
        (if h : v ∈ weakPairLeft N then bL ⟨v, h⟩ else bR ⟨v, Finset.mem_compl.mpr h⟩ : Fin 2)) ↔
      ((∀ k ≠ j, eL.symm aL k = eL.symm bL k) ∧ (∀ k ≠ j, eR.symm aR k = eR.symm bR k)) := by
    constructor
    · intro hall
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · have hne : (⟨k.1, by omega⟩ : Fin (2 * N)) ∉ ({⟨j.1, by omega⟩, ⟨N + j.1, by omega⟩} : Finset (Fin (2 * N))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
          refine ⟨fun h => hk (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega)),
                  fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega⟩
        have hLmem : (⟨k.1, by omega⟩ : Fin (2 * N)) ∈ weakPairLeft N := by simp [weakPairLeft, k.2]
        simpa [hLmem, eL] using hall ⟨k.1, by omega⟩ hne
      · have hne : (⟨N + k.1, by omega⟩ : Fin (2 * N)) ∉ ({⟨j.1, by omega⟩, ⟨N + j.1, by omega⟩} : Finset (Fin (2 * N))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
          refine ⟨fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega,
                  fun h => hk (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega))⟩
        have hRmem : (⟨N + k.1, by omega⟩ : Fin (2 * N)) ∉ weakPairLeft N := by simp [weakPairLeft]
        simpa [hRmem, eR] using hall ⟨N + k.1, by omega⟩ hne
    · rintro ⟨h1, h2⟩ v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv; push_neg at hv
      by_cases hvL : v.1 < N
      · have hne : (⟨v.1, hvL⟩ : Fin N) ≠ j := fun he =>
          hv.1 (Fin.ext (by have h := congrArg Fin.val he; dsimp only at h ⊢; omega))
        have hmem : v ∈ weakPairLeft N := by simp [weakPairLeft, hvL]
        simpa [hmem, eL] using h1 ⟨v.1, hvL⟩ hne
      · have hne : (⟨v.1 - N, by omega⟩ : Fin N) ≠ j := fun he =>
          hv.2 (Fin.ext (by have h := congrArg Fin.val he; dsimp only at h ⊢; omega))
        have hmem : v ∉ weakPairLeft N := by simp [weakPairLeft, hvL]
        have heq_f : (⟨N + (v.1 - N), by omega⟩ : Fin (2 * N)) = v := Fin.ext (by dsimp only; omega)
        have hsub : (⟨⟨N + (v.1 - N), by omega⟩, Finset.mem_compl.mpr (by simp [weakPairLeft])⟩ : ↥(weakPairLeft N)ᶜ) =
            ⟨v, Finset.mem_compl.mpr hmem⟩ := Subtype.ext heq_f
        have h2' := h2 ⟨v.1 - N, by omega⟩ hne
        simp only [eR, Equiv.coe_fn_symm_mk] at h2'
        have hcast : ∀ (x y : ↥(weakPairLeft N)ᶜ), x = y → (aR x = bR x ↔ aR y = bR y) :=
          fun x y h => by subst h; rfl
        rw [dif_neg hmem, dif_neg hmem]
        exact (hcast _ _ hsub).mp h2'
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply]
  by_cases hc : ∀ v : Fin (2 * N),
      v ∉ ({⟨j.1, by omega⟩, ⟨N + j.1, by omega⟩} : Finset (Fin (2 * N))) →
        (if h : v ∈ weakPairLeft N then aL ⟨v, h⟩ else aR ⟨v, Finset.mem_compl.mpr h⟩ : Fin 2) =
        (if h : v ∈ weakPairLeft N then bL ⟨v, h⟩ else bR ⟨v, Finset.mem_compl.mpr h⟩ : Fin 2)
  · obtain ⟨h1, h2⟩ := hiff.mp hc
    rw [if_pos hc]
    have hLmem : (⟨j.1, by omega⟩ : Fin (2 * N)) ∈ weakPairLeft N := by simp [weakPairLeft, j.2]
    have hRmem : (⟨N + j.1, by omega⟩ : Fin (2 * N)) ∉ weakPairLeft N := by simp [weakPairLeft]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, dif_pos hLmem, dif_neg hRmem]
    change ↑(η / ↑N) * (pauliX (aL ⟨⟨j.1, by omega⟩, hLmem⟩) (bL ⟨⟨j.1, by omega⟩, hLmem⟩) *
        pauliX (aR ⟨⟨N + j.1, by omega⟩, Finset.mem_compl.mpr hRmem⟩) (bR ⟨⟨N + j.1, by omega⟩, Finset.mem_compl.mpr hRmem⟩)) =
      ↑(η / ↑N) * ((if ∀ k ≠ j, eL.symm aL k = eL.symm bL k then pauliX (eL.symm aL j) (eL.symm bL j) else 0) *
        (if ∀ k ≠ j, eR.symm aR k = eR.symm bR k then pauliX (eR.symm aR j) (eR.symm bR j) else 0))
    rw [if_pos h1, if_pos h2]
    rfl
  · rw [if_neg hc]
    by_cases h1 : ∀ k ≠ j, eL.symm aL k = eL.symm bL k
    · have h2 : ¬∀ k ≠ j, eR.symm aR k = eR.symm bR k := fun h2 => hc (hiff.mpr ⟨h1, h2⟩)
      change (0 : ℂ) = ↑(η / ↑N) * ((if ∀ k ≠ j, eL.symm aL k = eL.symm bL k then pauliX (eL.symm aL j) (eL.symm bL j) else 0) *
        (if ∀ k ≠ j, eR.symm aR k = eR.symm bR k then pauliX (eR.symm aR j) (eR.symm bR j) else 0))
      rw [if_pos h1, if_neg h2]; ring
    · change (0 : ℂ) = ↑(η / ↑N) * ((if ∀ k ≠ j, eL.symm aL k = eL.symm bL k then pauliX (eL.symm aL j) (eL.symm bL j) else 0) *
        (if ∀ k ≠ j, eR.symm aR k = eR.symm bR k then pauliX (eR.symm aR j) (eR.symm bR j) else 0))
      rw [if_neg h1]; ring

/-- **Corollary 3** (`cor:isit_iff`, `cor_iff`):
    A Rényi order `α > 0` is strength-controlled if and only if `α ≥ 1 / 2`.
    Moreover, no sublinear function of `β · λ_H(L)` bounds `S_α` for any `α ≥ 1 / 2`. -/
theorem cor_iff {α : ℝ} (hα : 0 < α) :
    IsStrengthControlled α ↔ 1 / 2 ≤ α := by
  constructor
  · intro ⟨_, f, _, hf_bd⟩
    by_contra hlt
    push_neg at hlt
    have hdiv := (thm_tight_item2 zero_lt_one zero_lt_one hα hlt).1
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hdiv) (f 1 1 2 2 + 1)
    have hbd := hf_bd (2 * (N + 1)) (N + 1) 2 2 (weakPairHam (N + 1) (Nat.succ_pos N) 1)
      (weakPairLeft (N + 1)) 1 zero_le_one
    rw [weakPairHam_crossingStrength (N + 1) (Nat.succ_pos N) zero_lt_one,
      weakPairHam_bipartOp_eq_reindex (N + 1) (Nat.succ_pos N) 1,
      purifiedRenyi_reindex _ _ (weakPairOp_isHermitian (N + 1) 1) 1 α] at hbd
    linarith [hN N le_rfl]
  · exact cor_iff_ge

/-- Impossibility of sublinear scaling in `β · λ_H(L)` for every `α ≥ 1 / 2` (Corollary 3, part 2). -/
theorem cor_iff_no_sublinear {α : ℝ} (hα : 1 / 2 ≤ α)
    (g : ℝ → ℝ) (hsub : Tendsto (fun x : ℝ => g x / x) atTop (nhds 0)) :
    ¬∀ (n m d k : ℕ) (H : LocalHamiltonian n m d k) (L : Finset (Fin n)) (β : ℝ),
      0 ≤ β → purifiedRenyi (H.bipartOp L) β α ≤ g (β * H.crossingStrength L) := by
  intro hall
  have hc_pos : 0 < c_tight := by linarith [c_tight_bounds.1]
  have hev := (Metric.tendsto_atTop.mp hsub) c_tight hc_pos
  obtain ⟨M, hM⟩ := hev
  set x := max M 1
  have hx1 : 1 ≤ x := le_max_right _ _
  have hlt := hM x (le_max_left _ _)
  rw [Real.dist_eq, sub_zero] at hlt
  have hgx_lt : g x < c_tight * x := by
    have := (lt_of_abs_lt hlt); exact (div_lt_iff₀ (by linarith)).mp this
  set N := Nat.floor x
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx1).ne'
  have hbd := hall (2 * N) N 2 2 (weakPairHam N hN1 x) (weakPairLeft N) 1 zero_le_one
  rw [weakPairHam_crossingStrength N hN1 (by linarith), one_mul,
    weakPairHam_bipartOp_eq_reindex N hN1 x,
    purifiedRenyi_reindex _ _ (weakPairOp_isHermitian N x) 1 α] at hbd
  have ht3 := (thm_tight_item3 (β := 1) (η := x) zero_lt_one (by linarith) (by linarith)).2.2 α hα
  rw [one_mul] at ht3
  linarith

end WeakPairFamily

end PurifiedGibbs

