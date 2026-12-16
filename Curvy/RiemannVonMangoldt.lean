module

public import Curvy.CountingJensen
public import Curvy.WindowEnergy

/-! # The Riemann–von Mangoldt estimate, with analytic multiplicities

All three zeta edges are controlled at every off-ordinate height at least
four. The existing right-limit argument includes points on the upper edge.
The spectral mass counts both signs of each height.
-/

@[expose] public section
namespace Curvy.Counting
open Filter Asymptotics
open scoped Real Topology
noncomputable section

def turnRate := π * (1 + (Real.log 8 + eulerBound + 1) / Real.log (5/4))
def rate := (|arch 2 - main 2| + 17 + 2 * eulerBound + 2 * turnRate + π/4) / (2*π)

private theorem log_four {T : ℝ} (ht : 4 ≤ T) : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

private theorem turn_estimate {T y : ℝ} (ht : 4 ≤ T)
    (ho : offOrdinate T) (hy : |y| = T) : |(turn y).im| ≤ turnRate * Real.log T := by
  apply (turn_jensen ht ho hy).trans
  have h := log_four ht
  have hp : 0 ≤ eulerBound := tsum_nonneg fun _ => norm_nonneg _
  have hn := Real.log_pos (show (1:ℝ) < 5/4 by norm_num)
  have he : 0 ≤ Real.log 8 + eulerBound := add_nonneg (Real.log_nonneg (by norm_num)) hp
  rw [turnRate,mul_assoc, add_mul,one_mul,div_mul_eq_mul_div]
  gcongr
  nlinarith

theorem estimate {T : ℝ} (ht : 4 ≤ T) (ho : offOrdinate T) :
    |(zetaZeroCount T : ℝ) - smoothCount T| ≤ rate * Real.log T := by
  have hh := count_identity (by linarith : 0 < T) ho
  have he : 2*π * ((zetaZeroCount T : ℝ) - smoothCount T) =
      (arch T - main T) + (rightEdge T).re + (turn (-T)).im - (turn T).im + π/4 := by
    rw [show 2*π * ((zetaZeroCount T : ℝ) - smoothCount T) =
      2*π * ((zetaZeroCount T : ℝ) - 1) - main T + π/4 by
        unfold main smoothCount; field_simp; ring, hh]; ring
  have h := log_four ht
  have ha := arch_estimate (by linarith : 2 ≤ T)
  have hb := right_bound T
  have hc := turn_estimate ht ho (show |-T| = T by rw [abs_neg,abs_of_pos (by linarith)])
  have hd := turn_estimate ht ho (abs_of_pos (show 0 < T by linarith))
  have hE : 0 ≤ eulerBound := tsum_nonneg fun _ => norm_nonneg _
  have hk := mul_le_mul_of_nonneg_left h (show 0 ≤ |arch 2 - main 2| + 2*eulerBound + π/4
    by positivity)
  rw [rate, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm,
    ← abs_of_pos (show 0 < 2*π by positivity)]
  rw [← abs_mul, he, abs_le]
  constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,
    (abs_le.mp hb).2,(abs_le.mp hc).1,(abs_le.mp hc).2,(abs_le.mp hd).1,
    (abs_le.mp hd).2, Real.pi_pos]

/-- The same constant, including every zero at the endpoint. -/
theorem inclusive_estimate {T : ℝ} (ht : 4 ≤ T) :
    |(zetaZeroCount T : ℝ) - smoothCount T| ≤ rate * Real.log T :=
  inclusive_at (by linarith) fun _ h => estimate (ht.trans h.le)

theorem off_bound : offOrdinateBound :=
  ⟨rate, (eventually_ge_atTop 4).mono fun _ ht => estimate ht⟩

end
end Curvy.Counting

namespace Curvy
open Filter Asymptotics
open scoped Real Topology

/-- The inclusive positive-height zero count in the open strip. -/
theorem riemann_von_mangoldt :
    (fun T => (zetaZeroCount T : ℝ) - smoothCount T) =O[atTop] Real.log :=
  inclusive_error Counting.off_bound

theorem zero_count_limits :
    Tendsto (fun T => ((zetaZeroCount T : ℝ) - T * Real.log T / (2 * π)) / T)
      atTop (𝓝 linearCoefficient) ∧
    Tendsto (fun T => (zetaZeroCount T : ℝ) / (T * Real.log T))
      atTop (𝓝 (1 / (2 * π))) :=
  counting_limits Counting.off_bound

theorem Geometry.window_mass_eq (N : ℕ) : Geometry.windowMass N = 2 * (zetaZeroCount N : ℝ) := by
  rw [Geometry.windowMass,Geometry.heightWindow, Finset.sum_map, ← Counting.two_sided_count]
  apply Finset.sum_congr rfl
  intro z _
  rw [Geometry.depth_eq]
  rfl

theorem Geometry.window_mass_error :
    (fun n : ℕ => Geometry.windowMass n - 2 * smoothCount n) =O[atTop]
      (fun n : ℕ => Real.log n) := by
  simp_rw [Geometry.window_mass_eq, ← mul_sub]
  exact (riemann_von_mangoldt.comp_tendsto tendsto_natCast_atTop_atTop).const_mul_left 2

end Curvy
