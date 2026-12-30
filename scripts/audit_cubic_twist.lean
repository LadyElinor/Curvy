import Curvy.Cubic.Galois
import Curvy.Cubic.Cohomology
import Curvy.Twisted.Trace
import Curvy.Twisted.Witness

-- Arithmetic action and choice of lifts
#print axioms Curvy.CubicField.disc
#print axioms Curvy.CubicField.exists_frame
#print axioms Curvy.CubicField.Frame.faithful
#print axioms Curvy.CubicField.place_exists
#print axioms Curvy.CubicField.Place.frob_action
#print axioms Curvy.CubicField.Place.unramified
#print axioms Curvy.CubicField.Place.unique
#print axioms Curvy.CubicField.independent
#print axioms Curvy.CubicField.Place.at_two
#print axioms Curvy.CubicField.Place.at_three
#print axioms Curvy.CubicField.full
#print axioms Curvy.CubicField.galoisEquiv

-- The bad prime
#print axioms Curvy.CubicField.Place.adapted_exists
#print axioms Curvy.CubicField.Place.ramified
#print axioms Curvy.CubicField.Place.inertia_swap
#print axioms Curvy.CubicField.Place.decomposition_eq_inertia
#print axioms Curvy.CubicField.inertia_order
#print axioms Curvy.CubicField.line_injective
#print axioms Curvy.CubicField.Place.fixed_iff_line
#print axioms Curvy.CubicField.Place.restricted
#print axioms Curvy.CubicField.realize_line

-- Packets, the cohomology of the label differential and Euler products
#print axioms Curvy.CubicField.at_good
#print axioms Curvy.CubicField.two
#print axioms Curvy.CubicField.three
#print axioms Curvy.CubicField.at_229
#print axioms Curvy.CubicField.pencil
#print axioms Curvy.CubicField.packets
#print axioms Curvy.CubicField.factors
#print axioms Curvy.CubicField.right_trace
#print axioms Curvy.CubicField.left_trace
#print axioms Curvy.Frobenius.Label.onto
#print axioms Curvy.Frobenius.Label.cycles
#print axioms Curvy.Frobenius.Label.realizes
#print axioms Curvy.Frobenius.Label.realizes_power
#print axioms Curvy.Frobenius.Label.trace
#print axioms Curvy.Frobenius.Label.cancellation
#print axioms Curvy.CubicField.on_kernel
#print axioms Curvy.CubicField.nontrivial
#print axioms Curvy.CubicField.cohomology_sum

-- Twisted cohomology, contours and the nonzero ordinary trace
#print axioms Curvy.Geometry.EntireLayers.active_iff
#print axioms Curvy.Geometry.EntireLayers.graded_trace
#print axioms Curvy.Twisted.primitive
#print axioms Curvy.Twisted.different
#print axioms Curvy.Twisted.right_completed
#print axioms Curvy.Twisted.left_completed
#print axioms Curvy.Twisted.strip
#print axioms Curvy.Twisted.graph
#print axioms Curvy.Twisted.normalized
#print axioms Curvy.Twisted.kernel
#print axioms Curvy.Twisted.image
#print axioms Curvy.Twisted.degreeOne
#print axioms Curvy.Twisted.trace
#print axioms Curvy.Twisted.clear_between
#print axioms Curvy.Twisted.finite_trace
#print axioms Curvy.Twisted.reflected_log
#print axioms Curvy.Twisted.right_signal
#print axioms Curvy.Twisted.left_signal
#print axioms Curvy.Twisted.packet_trace
#print axioms Curvy.Twisted.vanishes_on_boundary
#print axioms Curvy.Twisted.quartic_trace
#print axioms Curvy.Twisted.ordinary_image
#print axioms Curvy.Twisted.simple
#print axioms Curvy.Twisted.nonzero_trace
