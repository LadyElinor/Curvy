module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Conditional comparison with a multiplicity-weighted counting law

A positive limiting coefficient of T log T forces eventual domination of any
O(T) model. Identifying a particular counting function with the zeta-zero
count or proving its asymptotic requires separate input.
-/

public section

namespace Curvy

open Filter Asymptotics
open scoped Topology

/-- Any count with positive limiting T log T coefficient eventually exceeds
the absolute value of every O(T) model. -/
theorem linear_count_lt_log_count {M N : ℝ → ℝ} {c : ℝ}
    (hM : M =O[atTop] (fun T : ℝ ↦ T)) (hc : 0 < c)
    (hN : Tendsto (fun T ↦ N T / (T * Real.log T)) atTop (𝓝 c)) :
    ∀ᶠ T in atTop, |M T| < N T := by
  obtain ⟨K, hK⟩ := hM.bound
  have hhalf : 0 < c / 2 := half_pos hc
  filter_upwards [hK, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop (K / (c / 2)),
    hN.eventually_const_lt (half_lt_self hc)] with T hbound hT hlog hcount
  have hT0 : 0 < T := zero_lt_one.trans hT
  have hTlog : 0 < T * Real.log T := mul_pos hT0 (Real.log_pos hT)
  have hKlog : K < Real.log T * (c / 2) := (div_lt_iff₀ hhalf).1 hlog
  calc
    |M T| ≤ K * T := by simpa only [Real.norm_eq_abs, abs_of_pos hT0] using hbound
    _ < (Real.log T * (c / 2)) * T := mul_lt_mul_of_pos_right hKlog hT0
    _ = c / 2 * (T * Real.log T) := by ac_rfl
    _ < N T := (lt_div_iff₀ hTlog).1 hcount

/-- Specialization to the coefficient for positive zeta ordinates counted
with multiplicity, conditional on the stated asymptotic. -/
theorem linear_count_lt_of_riemann_von_mangoldt {M N : ℝ → ℝ}
    (hM : M =O[atTop] (fun T : ℝ ↦ T))
    (hN : Tendsto (fun T ↦ N T / (T * Real.log T)) atTop (𝓝 (1 / (2 * Real.pi)))) :
    ∀ᶠ T in atTop, |M T| < N T :=
  linear_count_lt_log_count hM (one_div_pos.mpr (mul_pos zero_lt_two Real.pi_pos)) hN

end Curvy
