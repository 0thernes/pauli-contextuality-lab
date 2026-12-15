/-
Pauli Contextuality Lab — Unified Exhaustive Axiom Audit across ALL THREE Tracks:
  Track 1 (`HoggarBound`): spectral floor, Kramers floor, saturation theory, infinite CCZ family,
    exact C3 optima (368/344), Jonah's Conjecture E (all 9 cases + spectra), N=4..5 ladders,
    TwoQubit & Hoggar witnesses (`d(W(5,2))=63`, `d(Q⁻(5,2))=9`), quantitative third-moment stability,
    Theorems 23–30 (`TrialityResiduals`, `PGRigidity`, `DesarguesQuasiQuadric`, `OctadOvoidQuadrics`,
    `OctadExact308`, `OvoidSplits960`, `NonadElliptic252`, `QuasiQuadricExact`, `Q7MinusKernelCerts`),
    and all 17 NonVacuity witnesses + 18 perturbed-bound refutations.
  Track 2 (`ContextualityTensor`): exact degrees `(7^k-5^k)/2` and `(6^k-4^k)/2`, Pauli bridge,
    actual union model, asymptotics, heterogeneous/general-seed theory, arbitrary-k Pauli
    realizations, and k-independent readout-noise thresholds (43 explicit declarations).
  Track 3 (`Evidence`): Peres-Mermin sharp setting-bias bound, finite adaptive-tree supermartingale
    hitting bound, concrete classical miscalibration counterexample (14 explicit declarations).
  Comparator Bridge (`Solution.lean`): all 37 cross-track `ComparatorTarget` theorems.
  PLUS an exhaustive `Lean.collectAxioms` metaprogram auditing EVERY single `theorem` in
  `HoggarBound`, `ContextualityTensor`, `Evidence`, and `PauliContextualityLab`.

Run: `cd lean && lake env lean VerifyAll.lean`
Every theorem must depend strictly on `[propext, Classical.choice, Quot.sound]` (or fewer).
-/
import Lean
import HoggarBound.Bound
import HoggarBound.Counting
import HoggarBound.Corollaries
import HoggarBound.Quadric
import HoggarBound.Kramers
import HoggarBound.Witness
import HoggarBound.TwoQubit
import HoggarBound.SaturationTheory
import HoggarBound.ConjectureECore
import HoggarBound.ConjectureECones
import HoggarBound.ConjectureE
import HoggarBound.ConjectureEExtras
import HoggarBound.AuditUpgrades
import HoggarBound.ConjectureECases
import HoggarBound.C3ExactOptima
import HoggarBound.CarrierFamily
import HoggarBound.SaturatedPhaseSix
import HoggarBound.NormPhaseFamily
import HoggarBound.ExactDegreesN4N5
import HoggarBound.TrialityResiduals
import HoggarBound.PGRigidity
import HoggarBound.DesarguesQuasiQuadric
import HoggarBound.OctadOvoidQuadrics
import HoggarBound.OctadExact308
import HoggarBound.OvoidSplits960
import HoggarBound.NonadElliptic252
import HoggarBound.QuasiQuadricExact
import HoggarBound.Q7MinusKernelCerts
import HoggarBound.Stability
import HoggarBound.NonVacuity
import ContextualityTensor
import ContextualityTensor.ActualModel
import ContextualityTensor.Asymptotics
import ContextualityTensor.Pauli
import ContextualityTensor.Support
import ContextualityTensor.PhysicalBridge
import ContextualityTensor.SeedSupport
import ContextualityTensor.GeneralTheory
import Evidence
import Solution

-- ============================================================================
-- Track 1: Baseline, Witnesses, Kramers, Saturation, Conjecture E, C3 Optima,
--          Infinite CCZ Family, N=4..5 Ladders, and NonVacuity (116 decls)
-- ============================================================================
#print axioms HoggarBound.hoggar_bound
#print axioms HoggarBound.three_qubit_contexts
#print axioms HoggarBound.mermin_peres
#print axioms HoggarBound.doily_contexts
#print axioms HoggarBound.degree_three_qubit
#print axioms HoggarBound.degree_three_qubit_elliptic

-- Theorem 2: Quaternionic / Kramers spectral floor and elliptic quadrics
#print axioms HoggarBound.kramers_even_mult
#print axioms HoggarBound.sum_cube_le_even_mult
#print axioms HoggarBound.trace_cube_le_kramers
#print axioms HoggarBound.hoggar_bound_quaternionic
#print axioms HoggarBound.hoggar_bound_quaternionic_violated
#print axioms HoggarBound.card_ellipticPoints
#print axioms HoggarBound.card_flags_elliptic
#print axioms HoggarBound.elliptic_fraction
#print axioms HoggarBound.three_qubit_elliptic_contexts
#print axioms HoggarBound.four_qubit_elliptic_contexts
#print axioms HoggarBound.five_qubit_elliptic_contexts

-- Theorems 3 & 4: Saturation equivalences, Pauli expansion of A², and (2^N - 1)|S| = □
#print axioms HoggarBound.sum_cube_eq_iff
#print axioms HoggarBound.matrix_eq_sum_pauli
#print axioms HoggarBound.opA_sq_eq
#print axioms HoggarBound.saturation_tfae
#print axioms HoggarBound.saturation_mul_isSquare

-- Lemmas 20 & 21 and the Universal Cubic-Trace Identity
#print axioms HoggarBound.ConjectureE.lemma20_jordan_action
#print axioms HoggarBound.ConjectureE.trace_completion_pow_eq
#print axioms HoggarBound.ConjectureE.trace_completion_cube_universal
#print axioms HoggarBound.ConjectureE.lemma21_trace_cube_sylvester
#print axioms HoggarBound.ConjectureE.lemma21_trace_cube_symm

-- Closed-form outside character sums S_O(s) across all nine vertex cases
#print axioms HoggarBound.ConjectureE.charSumOut_C1
#print axioms HoggarBound.ConjectureE.charSumOut_C3_C5
#print axioms HoggarBound.ConjectureE.charSumOut_C6
#print axioms HoggarBound.ConjectureE.charSumOut_C8
#print axioms HoggarBound.ConjectureE.charSumOut_C11_C14
#print axioms HoggarBound.ConjectureE.charSumOut_C12_C15

-- Theorem 19: Jonah's Conjecture E in all nine vertex cases
#print axioms HoggarBound.ConjectureE.c1_strict_law_fails
#print axioms HoggarBound.ConjectureE.c3_strict_law_fails
#print axioms HoggarBound.ConjectureE.c5_strict_law_fails
#print axioms HoggarBound.ConjectureE.c6_strict_law_fails
#print axioms HoggarBound.ConjectureE.c8_strict_law_fails
#print axioms HoggarBound.ConjectureE.c11_strict_law_fails
#print axioms HoggarBound.ConjectureE.c12_strict_law_fails
#print axioms HoggarBound.ConjectureE.c14_strict_law_fails
#print axioms HoggarBound.ConjectureE.c15_strict_law_fails
#print axioms HoggarBound.ConjectureE.jonah_conjecture_e_all_nine_cases

-- Corollary 18: General cone lift and C11 from C3 for every N ≥ 4
#print axioms HoggarBound.ConjectureE.cone_lift_opA_reindex
#print axioms HoggarBound.ConjectureE.cone_lift_carrier_charpoly
#print axioms HoggarBound.ConjectureE.cone_lift_completion_reindex
#print axioms HoggarBound.ConjectureE.cone_lift_completion_charpoly
#print axioms HoggarBound.ConjectureE.cone_lift_completion_trace_cube
#print axioms HoggarBound.ConjectureE.cone_lift_strict_law_fails
#print axioms HoggarBound.ConjectureE.corollary18_c11_from_c3

-- Corollary 16: Four-qubit C3 binary completion minima separation
#print axioms HoggarBound.ConjectureE.c3_quadForm_eq
#print axioms HoggarBound.ConjectureE.corollary16_sigmaA_lower
#print axioms HoggarBound.ConjectureE.corollary16_sigmaB_lower
#print axioms HoggarBound.ConjectureE.corollary16_sigmaB_witness
#print axioms HoggarBound.ConjectureE.corollary16_binary_minima_differ

-- AuditUpgrades: Asymptotics, Propositions 3/8/10, Clifford transport, spectra, SDP-dual C3
#print axioms HoggarBound.AuditUpgrades.floor_deficit_tendsto_zero
#print axioms HoggarBound.AuditUpgrades.full_space_fraction_tendsto_half
#print axioms HoggarBound.AuditUpgrades.hyperbolic_fraction_tendsto_half
#print axioms HoggarBound.AuditUpgrades.full_space_violated_fraction_eventually_gt
#print axioms HoggarBound.AuditUpgrades.elliptic_violated_fraction_eventually_gt
#print axioms HoggarBound.AuditUpgrades.exists_assignment_violated_le_half
#print axioms HoggarBound.AuditUpgrades.hyperbolic_fraction
#print axioms HoggarBound.AuditUpgrades.hyperbolic_violated_fraction_eventually_gt
#print axioms HoggarBound.ConjectureE.jonah_conjecture_e_formal_cases
#print axioms HoggarBound.AuditUpgrades.proposition3_commuting_qgt
#print axioms HoggarBound.AuditUpgrades.anticommuting_qgt
#print axioms HoggarBound.AuditUpgrades.proposition3_violated_iff
#print axioms HoggarBound.AuditUpgrades.proposition3_satisfied_iff
#print axioms HoggarBound.AuditUpgrades.proposition8_flat_state_qgt
#print axioms HoggarBound.AuditUpgrades.pure_state_pauli_sq_transform
#print axioms HoggarBound.AuditUpgrades.proposition10_two_character_sum
#print axioms HoggarBound.AuditUpgrades.proposition10_hyperplane_card
#print axioms HoggarBound.AuditUpgrades.clifford_preserves_symp
#print axioms HoggarBound.AuditUpgrades.clifford_transport_comm_product
#print axioms HoggarBound.AuditUpgrades.clifford_transport_opA
#print axioms HoggarBound.AuditUpgrades.clifford_transport_carrier_charpoly
#print axioms HoggarBound.AuditUpgrades.clifford_transport_completion_charpoly
#print axioms HoggarBound.AuditUpgrades.clifford_transport_strict_law_fails
#print axioms HoggarBound.AuditUpgrades.completionMat_isHermitian
#print axioms HoggarBound.AuditUpgrades.real_hermitian_charpoly_eq_iff_roots_eq
#print axioms HoggarBound.AuditUpgrades.strict_law_fails_to_spectra
#print axioms HoggarBound.AuditUpgrades.jonah_conjecture_e_all_nine_cases_spectra
#print axioms HoggarBound.AuditUpgrades.c3SdpBlock_pos_def
#print axioms HoggarBound.AuditUpgrades.c3_shift_quad_zero
#print axioms HoggarBound.AuditUpgrades.corollary16_sigmaB_sdp_lower
#print axioms HoggarBound.AuditUpgrades.corollary16_sigmaA_witness
#print axioms HoggarBound.AuditUpgrades.corollary16_binary_minima_tightened

-- C3ExactOptima: Exact global binary completion optima of four-qubit C3 (368 and 344, gap 24)
#print axioms HoggarBound.C3ExactOptima.corollary16_sigmaA_exact_lower
#print axioms HoggarBound.C3ExactOptima.corollary16_sigmaB_exact_lower
#print axioms HoggarBound.C3ExactOptima.corollary16_exact_binary_optima

-- SaturatedPhaseSix & NormPhaseFamily: Infinite non-closed pure-CCZ family |Ψ_{3m}⟩
#print axioms HoggarBound.det6_card
#print axioms HoggarBound.det6_contexts
#print axioms HoggarBound.det6_degree
#print axioms HoggarBound.NormPhaseFamily.detPhase_isFlatState
#print axioms HoggarBound.NormPhaseFamily.detSupport_card
#print axioms HoggarBound.NormPhaseFamily.detSupport_not_closed
#print axioms HoggarBound.NormPhaseFamily.detSupport_flags_card
#print axioms HoggarBound.NormPhaseFamily.infinite_nonclosed_saturated_family
#print axioms HoggarBound.NormPhaseFamily.infinite_nonclosed_family_contextual

-- ExactDegreesN4N5: Transvection invariance, CSS witnesses, ladders, unconditional bounds
#print axioms HoggarBound.ExactDegreesN4N5.transv_violatedLines_eq
#print axioms HoggarBound.ExactDegreesN4N5.q7minus_css_witness
#print axioms HoggarBound.ExactDegreesN4N5.w72_css_witness
#print axioms HoggarBound.ExactDegreesN4N5.q9plus_css_witness
#print axioms HoggarBound.ExactDegreesN4N5.d_W72_of_Q7minus
#print axioms HoggarBound.ExactDegreesN4N5.d_Q9plus_of_W72
#print axioms HoggarBound.ExactDegreesN4N5.w72_ge_1455
#print axioms HoggarBound.ExactDegreesN4N5.q9plus_ge_6444
#print axioms HoggarBound.ExactDegreesN4N5.lemma_L1_q7minus_section_le_92
#print axioms HoggarBound.ExactDegreesN4N5.lemma_L4_w52_hyperplane_le_21
#print axioms HoggarBound.ExactDegreesN4N5.exact_degrees_n4_n5_of_q7minus_315

-- Theorems 23–25: Triality Residuals, PG(N-1,2) Rigidity & Desargues Quasi-Quadric (25 decls)
#print axioms HoggarBound.TrialityResiduals.SolidSpread.spread_residual_ge_210
#print axioms HoggarBound.TrialityResiduals.q62_residual_ge_252
#print axioms HoggarBound.TrialityResiduals.aniso_plane_q5minus_ge_9
#print axioms HoggarBound.TrialityResiduals.dw52_residual_exact_zero
#print axioms HoggarBound.TrialityResiduals.m1_spread_residual_exact_210
#print axioms HoggarBound.TrialityResiduals.q62_residual_exact_252
#print axioms HoggarBound.TrialityResiduals.ovoid_residual_exact_252
#print axioms HoggarBound.PGRigidity.opA_realPoints_pgCssSign_decomp
#print axioms HoggarBound.PGRigidity.trace_opA_realPoints_pgCssSign_cube
#print axioms HoggarBound.PGRigidity.pgCssSign_violatedLines_real
#print axioms HoggarBound.PGRigidity.pg_rigidity_lower_bound_all_N
#print axioms HoggarBound.PGRigidity.pg_rigidity_n4
#print axioms HoggarBound.PGRigidity.pg_rigidity_n5
#print axioms HoggarBound.PGRigidity.pg_rigidity_n6
#print axioms HoggarBound.PGRigidity.pg_rigidity_n7
#print axioms HoggarBound.PGRigidity.pg_rigidity_n8
#print axioms HoggarBound.DesarguesQuasiQuadric.fiberFlip_card
#print axioms HoggarBound.DesarguesQuasiQuadric.fiberFlip_hyperplane_card
#print axioms HoggarBound.DesarguesQuasiQuadric.fiberFlip_n4_71_63
#print axioms HoggarBound.DesarguesQuasiQuadric.desargues_five_frame_and_10_3
#print axioms HoggarBound.DesarguesQuasiQuadric.ovoid_context_parabola
#print axioms HoggarBound.DesarguesQuasiQuadric.sb_aug_structural_properties
#print axioms HoggarBound.DesarguesQuasiQuadric.k95_bounds_53_55
#print axioms HoggarBound.DesarguesQuasiQuadric.k103_bounds_87_107
#print axioms HoggarBound.DesarguesQuasiQuadric.sb4flip_bounds_112_123
#print axioms HoggarBound.DesarguesQuasiQuadric.sb_aug_bounds_121_127

-- Theorem 26: Octad of 8 Quadratic W(5,2) Troilies & Union of 9 Ovoid Quadrics (13 decls)
#print axioms HoggarBound.OctadOvoidQuadrics.single_point_deletion_ge_303
#print axioms HoggarBound.OctadOvoidQuadrics.OffQuadricOctad.octad_troilies_flags_eq_erase
#print axioms HoggarBound.OctadOvoidQuadrics.OffQuadricOctad.octad_troilies_ge_303
#print axioms HoggarBound.OctadOvoidQuadrics.octad_troilies_bounds_303_308
#print axioms HoggarBound.OctadOvoidQuadrics.metodOctad_multiplicity_counts
#print axioms HoggarBound.OctadOvoidQuadrics.clifford_twoform_norm_le_12
#print axioms HoggarBound.OctadOvoidQuadrics.bipartite_cubic_bound_1123
#print axioms HoggarBound.OctadOvoidQuadrics.Ovoid4.flags_setD_eq_empty
#print axioms HoggarBound.OctadOvoidQuadrics.Ovoid4.mem_unionFlags_iff
#print axioms HoggarBound.OctadOvoidQuadrics.Ovoid4.q0_subset_unionFlags
#print axioms HoggarBound.OctadOvoidQuadrics.Ovoid4.card_unionFlags
#print axioms HoggarBound.OctadOvoidQuadrics.Ovoid4.nine_ovoid_quadrics_ge_1123
#print axioms HoggarBound.OctadOvoidQuadrics.nine_ovoid_quadrics_bounds_1123_1358

-- Theorem 26(a) Closed: Exact Universal Contextuality Degree 308 (OctadExact308, 6 decls)
#print axioms HoggarBound.OctadExact308.doily_ge_3
#print axioms HoggarBound.OctadExact308.q5plus_3q_ge_21
#print axioms HoggarBound.OctadExact308.q5plus_section_ge_21
#print axioms HoggarBound.OctadExact308.single_point_deletion_ge_308
#print axioms HoggarBound.OctadExact308.octad_troilies_ge_308
#print axioms HoggarBound.OctadExact308.octad_troilies_exact_308

-- Theorem 27: Complete 960-Ovoid Q+(7,2) Splits, AG(2,3) & Complex Cl_9 Identity (OvoidSplits960, 6 decls)
#print axioms HoggarBound.OvoidSplits960.pole_rigidity_and_all72_ag23
#print axioms HoggarBound.OvoidSplits960.all_960_ovoids_splits_taxonomy
#print axioms HoggarBound.OvoidSplits960.triple_grid_eight_pencil_and_spreads
#print axioms HoggarBound.OvoidSplits960.ovoid_weighted_sq_eq_sum_sq
#print axioms HoggarBound.OvoidSplits960.ovoid_hamiltonian_sq_eq_nine
#print axioms HoggarBound.OvoidSplits960.ovoid_splits_960_classification

-- Theorem 28: Punctured Elliptic Quadrics d(E') = 252 & Nonad 1,260-Lifting Bridge (NonadElliptic252, 9 decls)
#print axioms HoggarBound.NonadElliptic252.sum_ellipticNonadViolatedLines_eq_24
#print axioms HoggarBound.NonadElliptic252.nonad_ge_five_mul_of_elliptic_ge
#print axioms HoggarBound.NonadElliptic252.elliptic12_ge_53
#print axioms HoggarBound.NonadElliptic252.sum_intactSections_eq
#print axioms HoggarBound.NonadElliptic252.super_pigeonhole_le_89
#print axioms HoggarBound.NonadElliptic252.metod_eM_range_27_99
#print axioms HoggarBound.NonadElliptic252.metod_elliptic_attains_252
#print axioms HoggarBound.NonadElliptic252.metod_css_sign_1365_vs_1358
#print axioms HoggarBound.NonadElliptic252.nonad_ge_1260_of_section_le_89_bridge
#print axioms HoggarBound.NonadElliptic252.theorem_28_nonad_elliptic_252_bridge

-- Theorem 29: Exact GF(2) Negative-Parity-Circuit Closures of All Four Theorem 25 Quasi-Quadrics (6 decls)
#print axioms HoggarBound.QuasiQuadricExact.parity_circuit_packing_lower_bound
#print axioms HoggarBound.QuasiQuadricExact.k95_exact_degree_55
#print axioms HoggarBound.QuasiQuadricExact.k103_exact_degree_107
#print axioms HoggarBound.QuasiQuadricExact.sb4flip_exact_degree_123
#print axioms HoggarBound.QuasiQuadricExact.sb_aug_exact_degree_127
#print axioms HoggarBound.QuasiQuadricExact.theorem_29_quasi_quadric_exact_closures

-- Theorem 30: Universal 28x28 Kramers-Hermitian Soundness & Sharp Equality Orbits 41 & 24 (5 decls; all 42/42 in VerifyQ7Minus42.lean)
#print axioms HoggarBound.Q7MinusKernelCerts.lambda_kramers_block
#print axioms HoggarBound.Q7MinusKernelCerts.q7minus_orbit_cert_sound
#print axioms HoggarBound.Q7MinusKernelCerts.orb41_hoggar_ge_315
#print axioms HoggarBound.Q7MinusKernelCerts.orb24_tri420_ge_315
#print axioms HoggarBound.Q7MinusKernelCerts.theorem_30_kramers28_soundness_and_sharp_orbits

-- NonVacuity: Explicit existential non-vacuity witnesses & perturbed-bound refutations (35 decls)
#print axioms HoggarBound.NonVacuity.spectral_floor_nonvacuous
#print axioms HoggarBound.NonVacuity.kramers_nonvacuous
#print axioms HoggarBound.NonVacuity.saturation_tfae_nonvacuous
#print axioms HoggarBound.NonVacuity.conjecture_e_nonvacuous
#print axioms HoggarBound.NonVacuity.clifford_transport_nonvacuous
#print axioms HoggarBound.NonVacuity.cone_lift_nonvacuous
#print axioms HoggarBound.NonVacuity.norm_phase_family_nonvacuous
#print axioms HoggarBound.NonVacuity.c3_exact_optima_nonvacuous
#print axioms HoggarBound.NonVacuity.exact_degrees_ladders_nonvacuous
#print axioms HoggarBound.NonVacuity.propositions_qgt_twochar_nonvacuous
#print axioms HoggarBound.NonVacuity.triality_residuals_nonvacuous
#print axioms HoggarBound.NonVacuity.pg_rigidity_nonvacuous
#print axioms HoggarBound.NonVacuity.desargues_quasi_quadric_nonvacuous
#print axioms HoggarBound.NonVacuity.octad_ovoid_quadrics_nonvacuous
#print axioms HoggarBound.NonVacuity.nonad_elliptic_252_nonvacuous
#print axioms HoggarBound.NonVacuity.quasi_quadric_exact_nonvacuous
#print axioms HoggarBound.NonVacuity.kramers28_sharp_orbits_nonvacuous
#print axioms HoggarBound.NonVacuity.refute_w52_bound_64
#print axioms HoggarBound.NonVacuity.refute_q5minus_bound_10
#print axioms HoggarBound.NonVacuity.refute_w72_bound_1576
#print axioms HoggarBound.NonVacuity.refute_q9plus_bound_6976
#print axioms HoggarBound.NonVacuity.refute_c3_signA_bound_369
#print axioms HoggarBound.NonVacuity.refute_c3_signB_bound_345
#print axioms HoggarBound.NonVacuity.refute_square_k2_bound_13
#print axioms HoggarBound.NonVacuity.refute_pentagram_k2_bound_11
#print axioms HoggarBound.NonVacuity.refute_m1_spread_bound_211
#print axioms HoggarBound.NonVacuity.refute_q62_residual_bound_253
#print axioms HoggarBound.NonVacuity.refute_ovoid_residual_bound_253
#print axioms HoggarBound.NonVacuity.refute_octad_troilies_bound_309
#print axioms HoggarBound.NonVacuity.refute_nine_ovoid_quadrics_bound_1359
#print axioms HoggarBound.NonVacuity.refute_nonad_elliptic_bound_253
#print axioms HoggarBound.NonVacuity.refute_k95_bound_56
#print axioms HoggarBound.NonVacuity.refute_k103_bound_108
#print axioms HoggarBound.NonVacuity.refute_sb4flip_bound_124
#print axioms HoggarBound.NonVacuity.refute_sb_aug_bound_128

-- ============================================================================
-- Track 2: Exact Contextuality Degrees for Disjoint Mermin Configurations (16 decls)
-- ============================================================================
#print axioms ContextualityTensor.score_factorization
#print axioms ContextualityTensor.score_violations
#print axioms ContextualityTensor.square_minimum_closed_form
#print axioms ContextualityTensor.pentagram_minimum_closed_form
#print axioms ContextualityTensor.unionContext_injective
#print axioms ContextualityTensor.union_response
#print axioms ContextualityTensor.square_actual_context_count
#print axioms ContextualityTensor.pentagram_actual_context_count
#print axioms ContextualityTensor.square_epsilon_is_count_ratio
#print axioms ContextualityTensor.pentagram_epsilon_is_count_ratio
#print axioms ContextualityTensor.global_actual_square_minimum
#print axioms ContextualityTensor.global_actual_pentagram_minimum
#print axioms ContextualityTensor.square_epsilon_tends_to_one
#print axioms ContextualityTensor.pentagram_epsilon_tends_to_one
#print axioms ContextualityTensor.actual_square_epsilon_tends_to_one
#print axioms ContextualityTensor.actual_pentagram_epsilon_tends_to_one
#print axioms ContextualityTensor.actualMinViolations_square
#print axioms ContextualityTensor.actualMinViolations_pentagram
#print axioms ContextualityTensor.actual_square_min_epsilon_tends_to_one
#print axioms ContextualityTensor.actual_pentagram_min_epsilon_tends_to_one
#print axioms ContextualityTensor.pentagram_observables
#print axioms ContextualityTensor.pentagram_context_commute
#print axioms ContextualityTensor.pentagram_context_products
#print axioms ContextualityTensor.pentagram_complex_context
#print axioms ContextualityTensor.actual_six_qubit_pentagram_operator_sign
#print axioms ContextualityTensor.six_qubit_pentagram_complex_context
#print axioms ContextualityTensor.square_seed_support_eq_hs
#print axioms ContextualityTensor.pentagram_seed_support_eq_hs
#print axioms ContextualityTensor.square_kblock_support_iff
#print axioms ContextualityTensor.pentagram_kblock_support_iff
#print axioms ContextualityTensor.hetScore_factorization
#print axioms ContextualityTensor.multilinear_box_extrema
#print axioms ContextualityTensor.heterogeneous_endpoint_reduction
#print axioms ContextualityTensor.mixed_square_pentagram_minimum
#print axioms ContextualityTensor.sum_local_score_eq_zero
#print axioms ContextualityTensor.contextual_card_ge_two
#print axioms ContextualityTensor.general_seed_epsilon_tends_to_one
#print axioms ContextualityTensor.arbitrary_k_square_pauli_realization
#print axioms ContextualityTensor.arbitrary_k_pentagram_pauli_realization
#print axioms ContextualityTensor.noisyScore_closed_form
#print axioms ContextualityTensor.square_noise_threshold_iff
#print axioms ContextualityTensor.pentagram_noise_threshold_iff
#print axioms ContextualityTensor.noisy_normalized_score_tends_to_zero

-- ============================================================================
-- Track 3: Sequential Contextuality Evidence & Setting-Bias Bounds (14 decls)
-- ============================================================================
#print axioms Evidence.square_no_all_win
#print axioms Evidence.square_singleton_witness
#print axioms Evidence.sharp_minimum
#print axioms Evidence.success_upper_bound
#print axioms Evidence.defect_success_bound
#print axioms Evidence.ideal_observables
#print axioms Evidence.ideal_context_commutation
#print axioms Evidence.ideal_context_product
#print axioms Evidence.local_factor_bound
#print axioms Evidence.BetTree.finite_hitting_bound
#print axioms Evidence.naive_attack_prefix_crosses
#print axioms Evidence.naive_attack_prefix_probability
#print axioms Evidence.concrete_classical_false_positive
#print axioms Evidence.classical_square_node_valid

-- ============================================================================
-- Unified 37-Target Comparator Solution Bridge (37 decls)
-- ============================================================================
#print axioms PauliContextualityLab.ComparatorTarget.target_spectral_floor
#print axioms PauliContextualityLab.ComparatorTarget.target_kramers_floor
#print axioms PauliContextualityLab.ComparatorTarget.target_saturation_mul_isSquare
#print axioms PauliContextualityLab.ComparatorTarget.target_infinite_nonclosed_saturated_family
#print axioms PauliContextualityLab.ComparatorTarget.target_c3_exact_binary_optima
#print axioms PauliContextualityLab.ComparatorTarget.target_jonah_conjecture_e_all_nine_cases
#print axioms PauliContextualityLab.ComparatorTarget.target_w72_ge_1455
#print axioms PauliContextualityLab.ComparatorTarget.target_q9plus_ge_6444
#print axioms PauliContextualityLab.ComparatorTarget.target_disjoint_square_degree
#print axioms PauliContextualityLab.ComparatorTarget.target_disjoint_pentagram_degree
#print axioms PauliContextualityLab.ComparatorTarget.target_peres_mermin_sharp_minimum
#print axioms PauliContextualityLab.ComparatorTarget.target_sequential_hitting_bound
#print axioms PauliContextualityLab.ComparatorTarget.target_global_actual_square_minimum
#print axioms PauliContextualityLab.ComparatorTarget.target_global_actual_pentagram_minimum
#print axioms PauliContextualityLab.ComparatorTarget.target_actual_square_min_epsilon_tends_to_one
#print axioms PauliContextualityLab.ComparatorTarget.target_actual_pentagram_min_epsilon_tends_to_one
#print axioms PauliContextualityLab.ComparatorTarget.target_refute_w52_bound_64
#print axioms PauliContextualityLab.ComparatorTarget.target_refute_c3_signA_bound_369
#print axioms PauliContextualityLab.ComparatorTarget.target_heterogeneous_endpoint_reduction
#print axioms PauliContextualityLab.ComparatorTarget.target_mixed_square_pentagram_minimum
#print axioms PauliContextualityLab.ComparatorTarget.target_general_seed_epsilon_tends_to_one
#print axioms PauliContextualityLab.ComparatorTarget.target_arbitrary_k_square_pauli_realization
#print axioms PauliContextualityLab.ComparatorTarget.target_arbitrary_k_pentagram_pauli_realization
#print axioms PauliContextualityLab.ComparatorTarget.target_noise_thresholds_k_independent
#print axioms PauliContextualityLab.ComparatorTarget.target_spread_residual_ge_210
#print axioms PauliContextualityLab.ComparatorTarget.target_q62_residual_ge_252
#print axioms PauliContextualityLab.ComparatorTarget.target_ovoid_residual_exact_252
#print axioms PauliContextualityLab.ComparatorTarget.target_pg_rigidity_n8
#print axioms PauliContextualityLab.ComparatorTarget.target_fiberFlip_hyperplane_card
#print axioms PauliContextualityLab.ComparatorTarget.target_sb_aug_bounds_121_127
#print axioms PauliContextualityLab.ComparatorTarget.target_octad_troilies_bounds_303_308
#print axioms PauliContextualityLab.ComparatorTarget.target_nine_ovoid_quadrics_bounds_1123_1358
#print axioms PauliContextualityLab.ComparatorTarget.target_octad_troilies_exact_308
#print axioms PauliContextualityLab.ComparatorTarget.target_ovoid_splits_960_classification
#print axioms PauliContextualityLab.ComparatorTarget.target_nonad_elliptic_252_bridge
#print axioms PauliContextualityLab.ComparatorTarget.target_quasi_quadric_exact_closures
#print axioms PauliContextualityLab.ComparatorTarget.target_kramers28_soundness_and_sharp_orbits

-- All-qubit C3 explicit carrier-family construction (Theorem 17, CarrierFamily.lean)
#print axioms HoggarBound.C3AllQubits.c3_strict_law_fails_general
#print axioms HoggarBound.C3AllQubits.c3_all_qubits_completion

-- Quantitative third-moment stability (HoggarBound.Stability, 6 decls)
#print axioms HoggarBound.moment_entry_le
#print axioms HoggarBound.shifted_square_sum
#print axioms HoggarBound.cubic_residual_identity
#print axioms HoggarBound.cubic_deficit_controls_top
#print axioms HoggarBound.spectrum_distance_identity
#print axioms HoggarBound.exists_near_extremal_spectrum

-- ============================================================================
-- Exhaustive Metaprogram Audit: EVERY theorem across all four project namespaces
-- ============================================================================
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let prefixes : Array Name := #[`HoggarBound, `ContextualityTensor, `Evidence, `PauliContextualityLab]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let all := env.constants.toList.filter fun (name, info) =>
    info.isTheorem && prefixes.any (fun p => p.isPrefixOf name)
  if all.isEmpty then
    throwError "No project theorems found for exhaustive axiom audit"
  let mut bad : Array String := #[]
  for (name, _) in all do
    let axioms ← Lean.collectAxioms name
    let forbidden := axioms.filter fun a => !allowed.contains a
    if !forbidden.isEmpty then
      bad := bad.push s!"{name}: {forbidden}"
  if !bad.isEmpty then
    throwError s!"Disallowed axioms detected across project theorems:\n{String.intercalate "\n" bad.toList}"
  logInfo m!"ALL_THEOREMS_AXIOM_AUDIT_PASS: checked {all.length} theorems (kernel theorem constants across HoggarBound, ContextualityTensor, Evidence, PauliContextualityLab; authored source declarations counted separately in lean/README.md) — 0 disallowed axioms."
