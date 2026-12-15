import Curvy.PrimeOrders.FullDepth
import Curvy.PrimeOrders.Integrated
import Curvy.PrimeOrders.Readings
import Curvy.PrimeOrders.ZeroWeights

open Curvy.PrimeOrders

-- Read types as well as axioms to see the coefficient and global hypotheses.
#check Isolated.optimum
#check LocalX.step_four_five
#check LocalX.step_general
#check Isolated.five_exception
#check LocalX.Coefficients.measured_readings
#check LocalX.Coefficients.side_point
#check LocalX.combined_lower
#check LocalX.height

#print axioms Curvy.PrimeOrders.Isolated.support
#print axioms Curvy.PrimeOrders.Isolated.off
#print axioms Curvy.PrimeOrders.Isolated.scale_short
#print axioms Curvy.PrimeOrders.Isolated.scale_long
#print axioms Curvy.PrimeOrders.Isolated.optimum
#print axioms Curvy.PrimeOrders.Isolated.mean_eq
#print axioms Curvy.PrimeOrders.Isolated.three
#print axioms Curvy.PrimeOrders.Isolated.four
#print axioms Curvy.PrimeOrders.Isolated.five
#print axioms Curvy.PrimeOrders.Isolated.four_to_five
#print axioms Curvy.PrimeOrders.Isolated.increment
#print axioms Curvy.PrimeOrders.Isolated.limiting
#print axioms Curvy.PrimeOrders.Isolated.slope_range
#print axioms Curvy.PrimeOrders.Isolated.dominates
#print axioms Curvy.PrimeOrders.Isolated.unmeasured
#print axioms Curvy.PrimeOrders.Isolated.full_optimum
#print axioms Curvy.PrimeOrders.Isolated.full_mean
#print axioms Curvy.PrimeOrders.Isolated.bonus
#print axioms Curvy.PrimeOrders.Isolated.five_exception

#print axioms Curvy.PrimeOrders.LocalX.count
#print axioms Curvy.PrimeOrders.LocalX.lift_four
#print axioms Curvy.PrimeOrders.LocalX.lift_cube
#print axioms Curvy.PrimeOrders.LocalX.one_flag
#print axioms Curvy.PrimeOrders.LocalX.flag_contact
#print axioms Curvy.PrimeOrders.LocalX.inner
#print axioms Curvy.PrimeOrders.LocalX.outer
#print axioms Curvy.PrimeOrders.LocalX.twelve
#print axioms Curvy.PrimeOrders.LocalX.four_branches
#print axioms Curvy.PrimeOrders.LocalX.quarters
#print axioms Curvy.PrimeOrders.LocalX.contacts
#print axioms Curvy.PrimeOrders.LocalX.average
#print axioms Curvy.PrimeOrders.LocalX.full_average
#print axioms Curvy.PrimeOrders.LocalX.adjusted_average
#print axioms Curvy.PrimeOrders.LocalX.side_units
#print axioms Curvy.PrimeOrders.LocalX.side_value
#print axioms Curvy.PrimeOrders.LocalX.side_average
#print axioms Curvy.PrimeOrders.LocalX.displacement
#print axioms Curvy.PrimeOrders.LocalX.main_eq
#print axioms Curvy.PrimeOrders.LocalX.step_four_five
#print axioms Curvy.PrimeOrders.LocalX.step_general
#print axioms Curvy.PrimeOrders.LocalX.margin
#print axioms Curvy.PrimeOrders.LocalX.side_sum
#print axioms Curvy.PrimeOrders.LocalX.measured_lower
#print axioms Curvy.PrimeOrders.LocalX.combined_lower
#print axioms Curvy.PrimeOrders.LocalX.rated
#print axioms Curvy.PrimeOrders.LocalX.total_integrated
#print axioms Curvy.PrimeOrders.LocalX.height

#print axioms Curvy.PrimeOrders.LocalX.Coefficients.power_error
#print axioms Curvy.PrimeOrders.LocalX.Coefficients.root
#print axioms Curvy.PrimeOrders.LocalX.Coefficients.integer
#print axioms Curvy.PrimeOrders.LocalX.Coefficients.divisible
#print axioms Curvy.PrimeOrders.LocalX.Coefficients.near_four
#print axioms Curvy.PrimeOrders.LocalX.Coefficients.inner_coeff
#print axioms Curvy.PrimeOrders.LocalX.Coefficients.measured_flag
#print axioms Curvy.PrimeOrders.LocalX.Coefficients.outer_points
#print axioms Curvy.PrimeOrders.LocalX.Coefficients.side_point
#print axioms Curvy.PrimeOrders.LocalX.Coefficients.residual
#print axioms Curvy.PrimeOrders.LocalX.Coefficients.output_product
#print axioms Curvy.PrimeOrders.LocalX.Coefficients.two_readings
#print axioms Curvy.PrimeOrders.LocalX.Coefficients.measured_readings
