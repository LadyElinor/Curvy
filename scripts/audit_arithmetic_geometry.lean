import Curvy.SymbolQuotients
import Curvy.Redei
import Curvy.TransverseAdjoint
import Curvy.LayerEnergy

-- Steinberg
#print axioms Curvy.Steinberg.left
#print axioms Curvy.Steinberg.right
#print axioms Curvy.Steinberg.stein
#print axioms Curvy.Steinberg.div_left
#print axioms Curvy.Steinberg.div_right
#print axioms Curvy.Steinberg.Pairing.read_letter
#print axioms Curvy.Steinberg.Pairing.descend_sym
#print axioms Curvy.Steinberg.three_five_relation
#print axioms Curvy.Steinberg.four_kills
#print axioms Curvy.Steinberg.rational_vanishes

-- TameFive
#print axioms Curvy.Steinberg.Five.normalized
#print axioms Curvy.Steinberg.Five.lead_mul
#print axioms Curvy.Steinberg.Five.mul_left
#print axioms Curvy.Steinberg.Five.mul_right
#print axioms Curvy.Steinberg.Five.tame_neg
#print axioms Curvy.Steinberg.Five.sum_one
#print axioms Curvy.Steinberg.Five.residue
#print axioms Curvy.Steinberg.Five.double_ne
#print axioms Curvy.Steinberg.exact_order

-- SymbolPhases
#print axioms Curvy.Steinberg.symbol_powers
#print axioms Curvy.Steinberg.read_iff
#print axioms Curvy.Steinberg.return_loss
#print axioms Curvy.Steinberg.moebius_obstruction

-- SymbolQuotients
#print axioms Curvy.Steinberg.level_zero_iff
#print axioms Curvy.Steinberg.lower_apply
#print axioms Curvy.Steinberg.level_one
#print axioms Curvy.Steinberg.level_two_double
#print axioms Curvy.Steinberg.level_order
#print axioms Curvy.Steinberg.completed_order
#print axioms Curvy.Steinberg.read_reduced

-- Redei
#print axioms Curvy.Redei.norm_solution
#print axioms Curvy.Redei.conjugate_product
#print axioms Curvy.Redei.inputs
#print axioms Curvy.Redei.pairs61
#print axioms Curvy.Redei.pairs241
#print axioms Curvy.Redei.values61
#print axioms Curvy.Redei.values241
#print axioms Curvy.Redei.sign61
#print axioms Curvy.Redei.sign241
#print axioms Curvy.Redei.frobenius61
#print axioms Curvy.Redei.frobenius241
#print axioms Curvy.Redei.nonsplit61
#print axioms Curvy.Redei.split241
#print axioms Curvy.Redei.same_profile
#print axioms Curvy.Redei.no_pair_rule
#print axioms Curvy.Redei.first_involutive
#print axioms Curvy.Redei.second_involutive
#print axioms Curvy.Redei.commutator
#print axioms Curvy.Redei.commutator_at_61

-- TransverseHaar
#print axioms Curvy.Transverse.comap_index
#print axioms Curvy.Transverse.dilation_injective
#print axioms Curvy.Transverse.dilation_continuous
#print axioms Curvy.Transverse.range_dilation
#print axioms Curvy.Transverse.image_index
#print axioms Curvy.Transverse.embedding
#print axioms Curvy.Transverse.range_mass
#print axioms Curvy.Transverse.comap_dilation
#print axioms Curvy.Transverse.image_mass

-- TransverseEnergy
#print axioms Curvy.Transverse.push_apply
#print axioms Curvy.Transverse.push_zero
#print axioms Curvy.Transverse.inverse_factor
#print axioms Curvy.Transverse.push_integrable
#print axioms Curvy.Transverse.push_energy
#print axioms Curvy.Transverse.preserves_iff
#print axioms Curvy.Transverse.single_rate_iff
#print axioms Curvy.Transverse.misses_one
#print axioms Curvy.Transverse.transfer_reciprocal

-- TransverseAdjoint
#print axioms Curvy.Transverse.amplitude_pos
#print axioms Curvy.Transverse.retreat_push
#print axioms Curvy.Transverse.push_retreat
#print axioms Curvy.Transverse.retreat_integrable
#print axioms Curvy.Transverse.adjoint_pairing
#print axioms Curvy.Transverse.retreat_cylinder

-- WindowEnergy
#print axioms Curvy.Geometry.depth_pos
#print axioms Curvy.Geometry.mass_nonneg
#print axioms Curvy.Geometry.window_mem
#print axioms Curvy.Geometry.window_flip
#print axioms Curvy.Geometry.step_norm
#print axioms Curvy.Geometry.reciprocal
#print axioms Curvy.Geometry.balanced_iff
#print axioms Curvy.Geometry.reflected_energy
#print axioms Curvy.Geometry.imbalance_nonneg
#print axioms Curvy.Geometry.imbalance_zero
#print axioms Curvy.Geometry.excess_identity
#print axioms Curvy.Geometry.energy_lower
#print axioms Curvy.Geometry.excess_mono
#print axioms Curvy.Geometry.energy_upper_iff
#print axioms Curvy.Geometry.rh_iff_one_step
#print axioms Curvy.Geometry.rh_iff_small_excess
#print axioms Curvy.Geometry.initial_energy
#print axioms Curvy.Geometry.evolved_energy
#print axioms Curvy.Geometry.rh_iff_unit_contraction

-- TracePositivity
#print axioms Curvy.Geometry.trace_zero_time
#print axioms Curvy.Geometry.kernel_factor
#print axioms Curvy.Geometry.trace_squares
#print axioms Curvy.Geometry.trace_positive_of_upper
#print axioms Curvy.Geometry.witness_value
#print axioms Curvy.Geometry.witness_iff
#print axioms Curvy.Geometry.sharp_bound_iff
#print axioms Curvy.Geometry.trace_positive_iff
#print axioms Curvy.Geometry.rh_iff_trace_positive
#print axioms Curvy.Geometry.rh_iff_sharp_bound

-- LayerEnergy
#print axioms Curvy.Geometry.layerFlow_apply
#print axioms Curvy.Geometry.layer_nonneg
#print axioms Curvy.Geometry.layer_zero
#print axioms Curvy.Geometry.layer_initial
#print axioms Curvy.Geometry.layer_evolved
#print axioms Curvy.Geometry.layer_isometry_iff
#print axioms Curvy.Geometry.rh_iff_layer_isometry
