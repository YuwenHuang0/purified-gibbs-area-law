import PurifiedGibbs

/-!
# PurifiedGibbs.AxiomAudit

Checks core definitions and runs `#print axioms` on all 255 public theorems and lemmas
across all 7 proof modules (277 total theorem/lemma declarations including 22 private
helpers). Every declaration must depend strictly on Lean standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx` and zero custom axioms.
-/

open PurifiedGibbs

-- Core definitions
#check @PurifiedGibbs.IsStrengthControlled
#check @PurifiedGibbs.IsStrengthControlledInf
#check @PurifiedGibbs.projCrossNorm2
#check @PurifiedGibbs.projCrossNormInf

-- Basic.lean (99 public, 2 private)
#print axioms PurifiedGibbs.unitary_conjTranspose_mem
#print axioms PurifiedGibbs.unitary_mul_conjTranspose
#print axioms PurifiedGibbs.unitary_conjTranspose_mul
#print axioms PurifiedGibbs.hermitian_spectral_eq
#print axioms PurifiedGibbs.hermitian_trace_eq_sum_eigenvalues
#print axioms PurifiedGibbs.eigenvalues_sum_eq_trace_re
#print axioms PurifiedGibbs.hermitian_trace_im_zero
#print axioms PurifiedGibbs.complex_mul_star_self_re
#print axioms PurifiedGibbs.complex_star_mul_self_re
#print axioms PurifiedGibbs.complex_norm_sq_eq_normSq
#print axioms PurifiedGibbs.complex_re_le_norm
#print axioms PurifiedGibbs.posSemidef_conjTranspose_mul_mul
#print axioms PurifiedGibbs.posDef_mul_mul_conjTranspose_of_unitary
#print axioms PurifiedGibbs.posSemidef_smul_real_nonneg
#print axioms PurifiedGibbs.hsNorm_nonneg
#print axioms PurifiedGibbs.hsNorm_sq
#print axioms PurifiedGibbs.hsNorm_sq_eq_trace_re
#print axioms PurifiedGibbs.hsNorm_sq_eq_trace_mul_conj_re
#print axioms PurifiedGibbs.hsNorm_zero
#print axioms PurifiedGibbs.hsNorm_conjTranspose
#print axioms PurifiedGibbs.hsNorm_smul
#print axioms PurifiedGibbs.hsNorm_real_smul
#print axioms PurifiedGibbs.hsNorm_add_le
#print axioms PurifiedGibbs.hsNorm_eq_zero_iff
#print axioms PurifiedGibbs.hsNorm_kronecker
#print axioms PurifiedGibbs.hsNorm_diagonal
#print axioms PurifiedGibbs.hsNorm_one
#print axioms PurifiedGibbs.hsNorm_reindex
#print axioms PurifiedGibbs.opNorm_nonneg
#print axioms PurifiedGibbs.opNorm_mulVec_le
#print axioms PurifiedGibbs.opNorm_le_of_mulVec
#print axioms PurifiedGibbs.opNorm_zero
#print axioms PurifiedGibbs.opNorm_smul
#print axioms PurifiedGibbs.opNorm_real_smul
#print axioms PurifiedGibbs.opNorm_add_le
#print axioms PurifiedGibbs.opNorm_mul_le
#print axioms PurifiedGibbs.opNorm_one_le
#print axioms PurifiedGibbs.opNorm_one_eq_one
#print axioms PurifiedGibbs.euclidean_norm_sq
#print axioms PurifiedGibbs.euclidean_inner_mulVec
#print axioms PurifiedGibbs.euclidean_inner_self_re
#print axioms PurifiedGibbs.opNorm_conjTranspose
#print axioms PurifiedGibbs.opNorm_unitary_left
#print axioms PurifiedGibbs.opNorm_unitary_right
#print axioms PurifiedGibbs.opNorm_diagonal_le
#print axioms PurifiedGibbs.opNorm_diagonal_eq_sup
#print axioms PurifiedGibbs.opNorm_hermitian_eq_sup_abs_eig
#print axioms PurifiedGibbs.abs_eig_le_opNorm
#print axioms PurifiedGibbs.hsNorm_unitary_left
#print axioms PurifiedGibbs.hsNorm_unitary_right
#print axioms PurifiedGibbs.hsNorm_mul_le_opNorm_hsNorm
#print axioms PurifiedGibbs.hsNorm_mul_le_hsNorm_opNorm
#print axioms PurifiedGibbs.opNorm_le_hsNorm
#print axioms PurifiedGibbs.opNorm_kronecker_le
#print axioms PurifiedGibbs.opNorm_reindex
#print axioms PurifiedGibbs.trace_posSemidef_mul_hermitian_eq
#print axioms PurifiedGibbs.abs_trace_posSemidef_mul_hermitian
#print axioms PurifiedGibbs.trace_posSemidef_mul_le_max_eig
#print axioms PurifiedGibbs.min_eig_le_trace_posSemidef_mul
#print axioms PurifiedGibbs.boltzmannOp_eq_hermFunc
#print axioms PurifiedGibbs.boltzmannOp_zero
#print axioms PurifiedGibbs.exp_add_of_commute_matrix
#print axioms PurifiedGibbs.map_exp_matrix
#print axioms PurifiedGibbs.boltzmannOp_add
#print axioms PurifiedGibbs.boltzmannOp_isHermitian
#print axioms PurifiedGibbs.boltzmannOp_posDef
#print axioms PurifiedGibbs.boltzmannOp_kronecker_sum
#print axioms PurifiedGibbs.Z_beta_eq_sum_exp
#print axioms PurifiedGibbs.Z_beta_pos
#print axioms PurifiedGibbs.Z_beta_trace_eq
#print axioms PurifiedGibbs.hsNorm_A_beta_sq
#print axioms PurifiedGibbs.hsNorm_boltzmannOp_half_sq
#print axioms PurifiedGibbs.Z_beta_kronecker_sum
#print axioms PurifiedGibbs.gibbsState_posDef
#print axioms PurifiedGibbs.gibbsState_trace
#print axioms PurifiedGibbs.hermFunc_mul
#print axioms PurifiedGibbs.hermFunc_isHermitian
#print axioms PurifiedGibbs.hermFunc_smul
#print axioms PurifiedGibbs.bipartiteRearrange_kronecker
#print axioms PurifiedGibbs.bipartiteRearrange_add
#print axioms PurifiedGibbs.bipartiteRearrange_smul
#print axioms PurifiedGibbs.hsNorm_bipartiteRearrange
#print axioms PurifiedGibbs.purifiedMarginalLL_isHermitian
#print axioms PurifiedGibbs.purifiedMarginalLL_posSemidef
#print axioms PurifiedGibbs.purifiedMarginalLL_trace
#print axioms PurifiedGibbs.renyiEntropy_half
#print axioms PurifiedGibbs.my_convexOn_rpow
#print axioms PurifiedGibbs.renyiEntropy_le_log_support_card
#print axioms PurifiedGibbs.minEntropy_le_renyiEntropy
#print axioms PurifiedGibbs.renyiEntropy_le_minEntropy_scaled
#print axioms PurifiedGibbs.renyiEntropy_antitone
#print axioms PurifiedGibbs.minEntropy_le_log_support_card
#print axioms PurifiedGibbs.purifiedMarginalLL_eigs_nonneg
#print axioms PurifiedGibbs.purifiedMarginalLL_eigs_sum
#print axioms PurifiedGibbs.purifiedRenyi_le_half
#print axioms PurifiedGibbs.purifiedMinEntropy_le_renyi
#print axioms PurifiedGibbs.purifiedRenyi_le_minEntropy_scaled
#print axioms PurifiedGibbs.relEntropy_eigenbasis_expand
#print axioms PurifiedGibbs.quantumRelEntropy_nonneg

-- CrossNorms.lean (41 public, 0 private)
#print axioms PurifiedGibbs.unitMatrix_apply
#print axioms PurifiedGibbs.hsNorm_unitMatrix
#print axioms PurifiedGibbs.opNorm_unitMatrix_le
#print axioms PurifiedGibbs.charpoly_diagonal_eq
#print axioms PurifiedGibbs.unitary_conj_diagonal_charpoly
#print axioms PurifiedGibbs.hermitian_charpoly_eq
#print axioms PurifiedGibbs.TensorDecomp.cost2_nonneg
#print axioms PurifiedGibbs.TensorDecomp.costInf_nonneg
#print axioms PurifiedGibbs.projCrossNorm2_bddBelow
#print axioms PurifiedGibbs.projCrossNormInf_bddBelow
#print axioms PurifiedGibbs.projCrossNorm2_nonempty
#print axioms PurifiedGibbs.projCrossNormInf_nonempty
#print axioms PurifiedGibbs.projCrossNorm2_nonneg
#print axioms PurifiedGibbs.projCrossNormInf_nonneg
#print axioms PurifiedGibbs.projCrossNorm2_le_decomp
#print axioms PurifiedGibbs.projCrossNormInf_le_decomp
#print axioms PurifiedGibbs.le_projCrossNorm2_of_forall
#print axioms PurifiedGibbs.le_projCrossNormInf_of_forall
#print axioms PurifiedGibbs.projCrossNorm2_kronecker_le
#print axioms PurifiedGibbs.projCrossNormInf_kronecker_le
#print axioms PurifiedGibbs.projCrossNorm2_zero
#print axioms PurifiedGibbs.projCrossNormInf_zero
#print axioms PurifiedGibbs.opNorm_le_projCrossNormInf
#print axioms PurifiedGibbs.projCrossNorm2_add_le
#print axioms PurifiedGibbs.projCrossNormInf_add_le
#print axioms PurifiedGibbs.projCrossNorm2_sum_le
#print axioms PurifiedGibbs.projCrossNormInf_sum_le
#print axioms PurifiedGibbs.projCrossNorm2_smul_le
#print axioms PurifiedGibbs.projCrossNormInf_smul_le
#print axioms PurifiedGibbs.projCrossNorm2_real_smul_le
#print axioms PurifiedGibbs.projCrossNormInf_real_smul_le
#print axioms PurifiedGibbs.projCrossNorm2_le_card_mul_hsNorm
#print axioms PurifiedGibbs.projCrossNorm2_le_card_mul_opNorm
#print axioms PurifiedGibbs.opSchmidtVals_nonneg
#print axioms PurifiedGibbs.opSchmidtVals_sq
#print axioms PurifiedGibbs.opSchmidtVals_sum_sq
#print axioms PurifiedGibbs.projCrossNorm2_eq_sum_opSchmidtVals
#print axioms PurifiedGibbs.purifiedMarginalLL_eigenvalues_multiset
#print axioms PurifiedGibbs.purifiedRenyi_eq_opSchmidtWeights
#print axioms PurifiedGibbs.purifiedRenyi_half_eq_sum_opSchmidtVals
#print axioms PurifiedGibbs.lem_schmidt_entropy

-- ProjectiveBounds.lean (30 public, 3 private)
#print axioms PurifiedGibbs.conjTranspose_kronecker'
#print axioms PurifiedGibbs.real_sinh_nonneg
#print axioms PurifiedGibbs.decoupledOp_isHermitian
#print axioms PurifiedGibbs.DecompTriple.hK0
#print axioms PurifiedGibbs.sepCost_nonempty
#print axioms PurifiedGibbs.altProd_update_diagonal_differentiable
#print axioms PurifiedGibbs.hsNorm_altProd_one_active
#print axioms PurifiedGibbs.altProd_diag_norm_bound
#print axioms PurifiedGibbs.hsNorm_alternating_boltzmann_le
#print axioms PurifiedGibbs.abs_projCrossNorm2_sub_le
#print axioms PurifiedGibbs.opNorm_pow_sub_pow_le
#print axioms PurifiedGibbs.opNorm_boltzmannOp_le
#print axioms PurifiedGibbs.opNorm_boltzmannOp_sub_linear
#print axioms PurifiedGibbs.lem_proj_op
#print axioms PurifiedGibbs.thm_entropic
#print axioms PurifiedGibbs.thm_entropic_inf
#print axioms PurifiedGibbs.hermFunc_log_gibbsState
#print axioms PurifiedGibbs.quantumRelEntropy_gibbs_eq
#print axioms PurifiedGibbs.bogoliubov_ineq
#print axioms PurifiedGibbs.sepCost_bddBelow
#print axioms PurifiedGibbs.sepCost_le_obj
#print axioms PurifiedGibbs.cor_var
#print axioms PurifiedGibbs.cor_var_inf
#print axioms PurifiedGibbs.swap2_isHermitian
#print axioms PurifiedGibbs.swap2_sq
#print axioms PurifiedGibbs.swap2_opNorm
#print axioms PurifiedGibbs.boltzmannOp_neg_swap2
#print axioms PurifiedGibbs.Z_beta_neg_swap2
#print axioms PurifiedGibbs.projCrossNorm2_boltzmann_swap2
#print axioms PurifiedGibbs.rem_pi_vs_op

-- SpectralBounds.lean (26 public, 10 private)
#print axioms PurifiedGibbs.lem_affinity
#print axioms PurifiedGibbs.spectralWidth_nonneg
#print axioms PurifiedGibbs.spectralWidth_le_two_opNorm
#print axioms PurifiedGibbs.trace_posSemidef_mul_le_maxEig
#print axioms PurifiedGibbs.minEig_le_trace_posSemidef_mul
#print axioms PurifiedGibbs.deltaLambda_nonempty
#print axioms PurifiedGibbs.deltaLambda_bddBelow
#print axioms PurifiedGibbs.deltaLambda_nonneg
#print axioms PurifiedGibbs.deltaLambda_le_triple
#print axioms PurifiedGibbs.overlap_le_sqrt_maxEig_marginal
#print axioms PurifiedGibbs.thm_spectral_inf
#print axioms PurifiedGibbs.thm_spectral
#print axioms PurifiedGibbs.spectral_le_norm_only
#print axioms PurifiedGibbs.pauliX_isHermitian
#print axioms PurifiedGibbs.pauliY_isHermitian
#print axioms PurifiedGibbs.pauliZ_isHermitian
#print axioms PurifiedGibbs.pauliX_sq
#print axioms PurifiedGibbs.pauliY_sq
#print axioms PurifiedGibbs.pauliZ_sq
#print axioms PurifiedGibbs.pauliX_opNorm
#print axioms PurifiedGibbs.pauliY_opNorm
#print axioms PurifiedGibbs.pauliZ_opNorm
#print axioms PurifiedGibbs.swap2_eq_pauli
#print axioms PurifiedGibbs.trace_swap2_mul_kronecker
#print axioms PurifiedGibbs.Z_beta_ising2
#print axioms PurifiedGibbs.prop_nondom

-- LocalAreaLaws.lean (19 public, 1 private)
#print axioms PurifiedGibbs.splitSpaceEquiv_apply
#print axioms PurifiedGibbs.splitSpaceEquiv_symm_apply
#print axioms PurifiedGibbs.embedLocal_isHermitian
#print axioms PurifiedGibbs.opNorm_embedLocal_le
#print axioms PurifiedGibbs.opNorm_embedLocal_eq
#print axioms PurifiedGibbs.card_subSpace_le
#print axioms PurifiedGibbs.LocalHamiltonian.term_isHermitian
#print axioms PurifiedGibbs.LocalHamiltonian.fullOp_isHermitian
#print axioms PurifiedGibbs.LocalHamiltonian.bipartOp_isHermitian
#print axioms PurifiedGibbs.LocalHamiltonian.crossingOp_isHermitian
#print axioms PurifiedGibbs.LocalHamiltonian.crossingStrength_nonneg
#print axioms PurifiedGibbs.LocalHamiltonian.crossingStrength_eq_sum_local
#print axioms PurifiedGibbs.LocalHamiltonian.opNorm_crossingOp_le
#print axioms PurifiedGibbs.LocalHamiltonian.bipartTerm_eq_left_kron
#print axioms PurifiedGibbs.LocalHamiltonian.bipartTerm_eq_right_kron
#print axioms PurifiedGibbs.term_tensorDecomp_small_left
#print axioms PurifiedGibbs.thm_local
#print axioms PurifiedGibbs.cor_area
#print axioms PurifiedGibbs.example_tfim

-- TermCountBounds.lean (18 public, 6 private)
#print axioms PurifiedGibbs.card_pos_eigs_le_tensorDecomp
#print axioms PurifiedGibbs.prop_term_count_commuting
#print axioms PurifiedGibbs.opNorm_adOp_le
#print axioms PurifiedGibbs.adOp_add_left
#print axioms PurifiedGibbs.adOp_add_right
#print axioms PurifiedGibbs.adOp_sum_left
#print axioms PurifiedGibbs.nestedAd_sum_right
#print axioms PurifiedGibbs.nestedAd_decoupled_decomp
#print axioms PurifiedGibbs.supportedOn_mono
#print axioms PurifiedGibbs.adOp_eq_zero_of_disjoint
#print axioms PurifiedGibbs.adOp_supportedOn_union
#print axioms PurifiedGibbs.nestedAd_term_opNorm_le
#print axioms PurifiedGibbs.bigradedC_eq_zero_of_lt
#print axioms PurifiedGibbs.bigradedC_norm_bound
#print axioms PurifiedGibbs.sum_choose_mul_succ
#print axioms PurifiedGibbs.bigradedC_decomp_card
#print axioms PurifiedGibbs.eckart_young_tail
#print axioms PurifiedGibbs.prop_term_count_high_temp

-- ThresholdSharpness.lean (22 public, 0 private)
#print axioms PurifiedGibbs.c_tight_bounds
#print axioms PurifiedGibbs.psi_div_two_x_ge_c_tight
#print axioms PurifiedGibbs.pairXX_comm
#print axioms PurifiedGibbs.pairXX_sq
#print axioms PurifiedGibbs.boltzmannOp_pairXX
#print axioms PurifiedGibbs.weakPair_renyi_formula
#print axioms PurifiedGibbs.weakPairOp_isHermitian
#print axioms PurifiedGibbs.thm_tight_item1
#print axioms PurifiedGibbs.thm_tight_item2
#print axioms PurifiedGibbs.thm_tight_item3
#print axioms PurifiedGibbs.cor_iff_ge
#print axioms PurifiedGibbs.cor_iff_inf
#print axioms PurifiedGibbs.weakPairHam_crossingStrength
#print axioms PurifiedGibbs.projMaxEnt_isHermitian
#print axioms PurifiedGibbs.projMaxEnt_sq
#print axioms PurifiedGibbs.projMaxEnt_trace
#print axioms PurifiedGibbs.projMaxEnt_opNorm
#print axioms PurifiedGibbs.prop_spec_sharp
#print axioms PurifiedGibbs.purifiedRenyi_reindex
#print axioms PurifiedGibbs.weakPairHam_bipartOp_eq_reindex
#print axioms PurifiedGibbs.cor_iff
#print axioms PurifiedGibbs.cor_iff_no_sublinear
