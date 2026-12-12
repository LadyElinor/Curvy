import Curvy

-- All named theorems introduced by the specialization and return calculations.

-- ArithmeticSpecialization
#print axioms Curvy.ArithmeticSpecialization.propagate_odd
#print axioms Curvy.ArithmeticSpecialization.phase_transition
#print axioms Curvy.ArithmeticSpecialization.phase_order
#print axioms Curvy.ArithmeticSpecialization.kernel_height
#print axioms Curvy.ArithmeticSpecialization.sector_central
#print axioms Curvy.ArithmeticSpecialization.sector_fixed
#print axioms Curvy.ArithmeticSpecialization.sector_independent
#print axioms Curvy.ArithmeticSpecialization.sectors_survive

-- BranchObstruction
#print axioms Curvy.BranchSupport.shifted_restrict
#print axioms Curvy.BranchSupport.diagonal_forward
#print axioms Curvy.BranchSupport.shift_forward
#print axioms Curvy.BranchSupport.shift_reverse
#print axioms Curvy.BranchSupport.shifted_independent
#print axioms Curvy.BranchSupport.restriction_not_injective

-- BranchPeriodicity
#print axioms Curvy.BranchSupport.restriction_central
#print axioms Curvy.BranchSupport.action_pow_mk
#print axioms Curvy.BranchSupport.action_pow_restrict
#print axioms Curvy.BranchSupport.action_pow_central
#print axioms Curvy.BranchSupport.tail_vanish
#print axioms Curvy.BranchSupport.periodic_iff
#print axioms Curvy.BranchSupport.solve_rows
#print axioms Curvy.BranchSupport.difference_iff
#print axioms Curvy.BranchSupport.unique_difference
#print axioms Curvy.BranchSupport.unique_inverse_difference

-- BranchSupport
#print axioms Curvy.BranchSupport.forward_reverse
#print axioms Curvy.BranchSupport.reverse_forward
#print axioms Curvy.BranchSupport.pow_center
#print axioms Curvy.BranchSupport.pow_row
#print axioms Curvy.BranchSupport.transient_iff
#print axioms Curvy.BranchSupport.finite_transient_iff
#print axioms Curvy.BranchSupport.restriction_apply
#print axioms Curvy.BranchSupport.restriction_onto
#print axioms Curvy.BranchSupport.finite_action
#print axioms Curvy.BranchSupport.finite_signed_trace

-- BranchWeights
#print axioms Curvy.BranchSupport.common_trace
#print axioms Curvy.BranchSupport.signed_weights

-- CountingLaw
#print axioms Curvy.thetaMain_count
#print axioms Curvy.zeroCount_right
#print axioms Curvy.inclusive_error
#print axioms Curvy.smooth_linear_limit
#print axioms Curvy.counting_limits
#print axioms Curvy.linear_below_actual_count

-- OddDescent
#print axioms Curvy.BranchSupport.advance_commutes
#print axioms Curvy.BranchSupport.advance_preserves_transient
#print axioms Curvy.BranchSupport.oddReturn_mk
#print axioms Curvy.BranchSupport.oddReturn_commutes
#print axioms Curvy.BranchSupport.common_injective
#print axioms Curvy.BranchSupport.odd_invariant_iff
#print axioms Curvy.BranchSupport.advance_primitive
#print axioms Curvy.BranchSupport.odd_difference_surjective
#print axioms Curvy.BranchSupport.mem_commonLine
#print axioms Curvy.BranchSupport.common_fixed

-- ReturnComparison
#print axioms Curvy.ReturnComparison.forces_eval
#print axioms Curvy.ReturnComparison.forces_line
#print axioms Curvy.ReturnComparison.exact_on_image
#print axioms Curvy.ReturnComparison.exact_preserves_eval
#print axioms Curvy.ReturnComparison.refine_eval
#print axioms Curvy.ReturnComparison.compatible_line
#print axioms Curvy.ReturnComparison.nontrivial_preimage
#print axioms Curvy.ReturnComparison.no_joint
#print axioms Curvy.ReturnComparison.no_joint_on_dyadic_quotient
#print axioms Curvy.ReturnComparison.linear_zero_on_dyadic_quotient
#print axioms Curvy.ReturnComparison.no_joint_restriction

-- ReversibleQuotient
#print axioms Curvy.ReversibleQuotient.power_zero_of_le
#print axioms Curvy.ReversibleQuotient.transient_forward
#print axioms Curvy.ReversibleQuotient.transient_reverse
#print axioms Curvy.ReversibleQuotient.reversible_forward
#print axioms Curvy.ReversibleQuotient.reversible_reverse
#print axioms Curvy.ReversibleQuotient.kills_transient
#print axioms Curvy.ReversibleQuotient.factor_unique
#print axioms Curvy.ReversibleQuotient.survives_embedding
