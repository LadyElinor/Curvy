import Curvy.PrimeOrders.Flags
import Curvy.PrimeOrders.Frequencies
import Curvy.PrimeOrders.Obstruction
import Curvy.PrimeOrders.Reduction
import Curvy.PrimeOrders.SharedInput

open Curvy.PrimeOrders

-- Show the hypotheses separately from foundational axiom dependencies.
#check dense
#check refined
#check total_of_sparse
#check obstruction
#check beal_of_comparison
#check fermat_of_beal

#print axioms Curvy.PrimeOrders.exact_order
#print axioms Curvy.PrimeOrders.collision
#print axioms Curvy.PrimeOrders.partition
#print axioms Curvy.PrimeOrders.selected_eq
#print axioms Curvy.PrimeOrders.cube_dvd
#print axioms Curvy.PrimeOrders.σ_bounds
#print axioms Curvy.PrimeOrders.σ_gap
#print axioms Curvy.PrimeOrders.witness
#print axioms Curvy.PrimeOrders.P_mul
#print axioms Curvy.PrimeOrders.σ_triple

#print axioms Curvy.PrimeOrders.SharedInput.isolated
#print axioms Curvy.PrimeOrders.SharedInput.range_iff
#print axioms Curvy.PrimeOrders.SharedInput.common
#print axioms Curvy.PrimeOrders.SharedInput.product

#print axioms Curvy.PrimeOrders.Frequencies.overlap_D
#print axioms Curvy.PrimeOrders.Frequencies.overlap_X
#print axioms Curvy.PrimeOrders.Frequencies.single
#print axioms Curvy.PrimeOrders.Frequencies.paired_formula
#print axioms Curvy.PrimeOrders.Frequencies.from_kernel
#print axioms Curvy.PrimeOrders.Frequencies.three_slots
#print axioms Curvy.PrimeOrders.Frequencies.double_formula
#print axioms Curvy.PrimeOrders.Frequencies.dyadic

#print axioms Curvy.PrimeOrders.Covers.root_count
#print axioms Curvy.PrimeOrders.Covers.invert
#print axioms Curvy.PrimeOrders.Covers.mem_fibre
#print axioms Curvy.PrimeOrders.Covers.base_sum
#print axioms Curvy.PrimeOrders.Covers.six_twelve
#print axioms Curvy.PrimeOrders.Covers.six_vertices
#print axioms Curvy.PrimeOrders.Covers.triangles_D
#print axioms Curvy.PrimeOrders.Covers.factor_X
#print axioms Curvy.PrimeOrders.Covers.triangles_X
#print axioms Curvy.PrimeOrders.Covers.separates
#print axioms Curvy.PrimeOrders.Covers.rational_flags

#print axioms Curvy.PrimeOrders.selected_reuse
#print axioms Curvy.PrimeOrders.tail_le_repeats
#print axioms Curvy.PrimeOrders.price_eq
#print axioms Curvy.PrimeOrders.bill_eq
#print axioms Curvy.PrimeOrders.beyond
#print axioms Curvy.PrimeOrders.dense
#print axioms Curvy.PrimeOrders.total_dense

#print axioms Curvy.PrimeOrders.pair_logs
#print axioms Curvy.PrimeOrders.pairs
#print axioms Curvy.PrimeOrders.two_sites
#print axioms Curvy.PrimeOrders.sharp
#print axioms Curvy.PrimeOrders.total_credit
#print axioms Curvy.PrimeOrders.total_log
#print axioms Curvy.PrimeOrders.total
#print axioms Curvy.PrimeOrders.total_of_sparse
#print axioms Curvy.PrimeOrders.refined
#print axioms Curvy.PrimeOrders.gap_refined

#print axioms Curvy.PrimeOrders.Sieve.drop
#print axioms Curvy.PrimeOrders.Sieve.avoid
#print axioms Curvy.PrimeOrders.obstruction
#print axioms Curvy.PrimeOrders.unbounded
#print axioms Curvy.PrimeOrders.tail_mono
#print axioms Curvy.PrimeOrders.unbounded_tail

#print axioms Curvy.PrimeOrders.ordered_exclusion
#print axioms Curvy.PrimeOrders.beal_of_comparison
#print axioms Curvy.PrimeOrders.fermat_of_beal
