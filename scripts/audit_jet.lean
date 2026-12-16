import Curvy.Jet.Trace

open Curvy.JetContent

-- Check the quantifiers on the common integer, local witnesses and both gap bounds.
#check coherent_power
#check unit_defect
#check companion_product
#check matches_iff
#check shared_iff
#check attained_peak
#check sharp_spectrum
#check determinant_gcd
#check many_jumps
#check many_linear_gaps
#check no_quarter_power
#check full_vanish
#check read_compatible
#check detects_sharp
#check average_reuse

-- Content
#print axioms Curvy.JetContent.coherent_power
#print axioms Curvy.JetContent.unit_defect
#print axioms Curvy.JetContent.content_eq
#print axioms Curvy.JetContent.jetMass_eq
#print axioms Curvy.JetContent.unit_content
#print axioms Curvy.JetContent.sharp_at_root
#print axioms Curvy.JetContent.balanced_readings
#print axioms Curvy.JetContent.correction_eq
#print axioms Curvy.JetContent.companion_product
#print axioms Curvy.JetContent.correction_pos
#print axioms Curvy.JetContent.least_gap
#print axioms Curvy.JetContent.correction_dvd
#print axioms Curvy.JetContent.correction_bound
#print axioms Curvy.JetContent.sandwich
#print axioms Curvy.JetContent.example_twelve
#print axioms Curvy.JetContent.example_seventy_two

-- Integer
#print axioms Curvy.JetContent.nat_bound
#print axioms Curvy.JetContent.nat_norm
#print axioms Curvy.JetContent.log_residue
#print axioms Curvy.JetContent.slope_matches
#print axioms Curvy.JetContent.dvd_iff_norms
#print axioms Curvy.JetContent.modEq_iff_norms
#print axioms Curvy.JetContent.matches_iff
#print axioms Curvy.JetContent.matched_mul
#print axioms Curvy.JetContent.gcd_norm
#print axioms Curvy.JetContent.joint_norm
#print axioms Curvy.JetContent.total_gcd
#print axioms Curvy.JetContent.total_mul

-- Balanced
#print axioms Curvy.JetContent.column_ball
#print axioms Curvy.JetContent.witt_ball
#print axioms Curvy.JetContent.local_witness
#print axioms Curvy.JetContent.shared_iff

-- Spectrum
#print axioms Curvy.JetContent.determinant
#print axioms Curvy.JetContent.spectrum
#print axioms Curvy.JetContent.one_class
#print axioms Curvy.JetContent.nonempty_class
#print axioms Curvy.JetContent.least_residue
#print axioms Curvy.JetContent.determinant_gcd

-- Sharp
#print axioms Curvy.JetContent.offsets_small
#print axioms Curvy.JetContent.avoided
#print axioms Curvy.JetContent.shifted_peak
#print axioms Curvy.JetContent.valid
#print axioms Curvy.JetContent.common_shift
#print axioms Curvy.JetContent.attained_peak
#print axioms Curvy.JetContent.sharp_spectrum

-- Mean
#print axioms Curvy.JetContent.rate_nonneg
#print axioms Curvy.JetContent.rate_eq
#print axioms Curvy.JetContent.rate_mul
#print axioms Curvy.JetContent.rate_prime
#print axioms Curvy.JetContent.mean_bound
#print axioms Curvy.JetContent.cumulative_succ
#print axioms Curvy.JetContent.odd_split
#print axioms Curvy.JetContent.scale_difference
#print axioms Curvy.JetContent.three_bound

-- Oscillation
#print axioms Curvy.JetContent.three_phases
#print axioms Curvy.JetContent.jumps_mono
#print axioms Curvy.JetContent.many_jumps
#print axioms Curvy.JetContent.jump

-- Gap
#print axioms Curvy.JetContent.divisor
#print axioms Curvy.JetContent.upper
#print axioms Curvy.JetContent.gap_mod_one
#print axioms Curvy.JetContent.gap_of_jump
#print axioms Curvy.JetContent.many_linear_gaps
#print axioms Curvy.JetContent.linear_gap
#print axioms Curvy.JetContent.no_quarter_power

-- Trace
#print axioms Curvy.JetContent.one_digit
#print axioms Curvy.JetContent.full_order
#print axioms Curvy.JetContent.ordinary_trace
#print axioms Curvy.JetContent.full_vanish
#print axioms Curvy.JetContent.full_readout
#print axioms Curvy.JetContent.read_compatible
#print axioms Curvy.JetContent.detects_sharp
#print axioms Curvy.JetContent.average_reuse
