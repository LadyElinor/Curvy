import Curvy.GuinandWeilWindows
import Curvy.GeometryTrace

/- Manuscript concordance. The full allowlist check is in audit_all.lean. -/

#check Curvy.Contour.guinand_weil
#check Curvy.Contour.prime_integer_sum
#check Curvy.Contour.finite_error
#check Curvy.Contour.spectral_windows
#check Curvy.Contour.window_transfer
#check Curvy.Contour.finite_windows
#check Curvy.Contour.test_eq
#check Curvy.Contour.entire
#check Curvy.Contour.test_line
#check Curvy.Contour.inversion
#check Curvy.Contour.packet_integral
#check Curvy.Contour.prime_integral
#check Curvy.Contour.gamma_shift
#check Curvy.Contour.gamma_pair
#check Curvy.Contour.gamma_integral
#check Curvy.Contour.reflected
#check Curvy.Contour.vertical_value
#check Curvy.Contour.kernel_boundary
#check Curvy.Contour.residues
#check Curvy.Contour.regular_zero_strip
#check Curvy.Contour.zero_principal
#check Curvy.Contour.pole_principal
#check Curvy.Contour.finite_formula
#check Curvy.Contour.disk_estimate
#check Curvy.Contour.separated_exists
#check Curvy.Contour.edge_estimate
#check Curvy.Contour.good_rectangles
#check Curvy.Contour.test_decay
#check Curvy.Contour.boundary_limit
#check Curvy.Contour.comparison_of_rectangles
#check Curvy.Contour.explicit_formula

#check Curvy.SpectralTests.reindex
#check Curvy.SpectralTests.even_eq
#check Curvy.SpectralTests.at_two
#check Curvy.SpectralTests.at_four
#check Curvy.SpectralTests.at_six
#check Curvy.SpectralTests.below_two

#check Curvy.SpectralTransform.pole_split
#check Curvy.SpectralTransform.pole_sum
#check Curvy.SpectralTransform.regular_diff

#check Curvy.StripDecay.strip_decay

#check Curvy.ZetaGrowth.outer_bound

#check Curvy.JensenCount.same_order
#check Curvy.JensenCount.log_count
#check Curvy.JensenCount.count_above
#check Curvy.JensenCount.zero_sum_unconditional
#check Curvy.JensenCount.log_tail

#check Curvy.ZeroTail.order_pos
#check Curvy.ZeroTail.mem_below
#check Curvy.ZeroTail.finite_tail_from

#check Curvy.Geometry.fixed_cell
#check Curvy.Geometry.transfer_trace
#check Curvy.Geometry.return_eq
#check Curvy.Geometry.local_stable
#check Curvy.Geometry.phaseTerm_eq
#check Curvy.Geometry.boundary_eq
#check Curvy.Geometry.active_iff
#check Curvy.Geometry.layer_scalar
#check Curvy.Geometry.graded_trace
#check Curvy.Geometry.symbol_eq
#check Curvy.Geometry.point_iff
#check Curvy.Geometry.depth_eq
#check Curvy.Geometry.block_eq
#check Curvy.Geometry.trace_sum
#check Curvy.Geometry.trace_formula
#check Curvy.Geometry.joint_limit
#check Curvy.Geometry.trace_windows

#print axioms Curvy.Contour.guinand_weil
#print axioms Curvy.Contour.finite_error
#print axioms Curvy.Contour.finite_windows
#print axioms Curvy.Geometry.trace_formula
#print axioms Curvy.Geometry.joint_limit
