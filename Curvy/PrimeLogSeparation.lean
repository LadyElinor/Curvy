module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-! # Quantitative separation of finite log-time atoms

A narrow reusable ingredient from the prime-rounding argument of
openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
`Primes/Round/Proof.lean` (private `log_separation`).
Checked here independently, without importing that proof or assuming RH.
-/

@[expose] public section
namespace Curvy.PrimeLogSeparation

open Real

/-- Distinct positive integer atoms below a common cutoff are separated
by at least the reciprocal cutoff. Primality is not needed. -/
theorem log_separation {U : ℝ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (haU : (a : ℝ) ≤ U)
    (hbU : (b : ℝ) ≤ U) (hne : a ≠ b) :
    1 / U ≤ |log (a : ℝ) - log (b : ℝ)| := by
  wlog h : b < a
  · rw [abs_sub_comm]
    exact this hb ha hbU haU hne.symm (lt_of_le_of_ne (le_of_not_gt h) hne)
  have hapos : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbpos : 0 < (b : ℝ) := by exact_mod_cast hb
  have hgap : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h
  calc
    1 / U ≤ 1 / (a : ℝ) := one_div_le_one_div_of_le hapos haU
    _ ≤ ((a : ℝ) - b) / a := div_le_div_of_nonneg_right (by linarith) hapos.le
    _ = 1 - ((a : ℝ) / b)⁻¹ := by rw [inv_div, one_sub_div hapos.ne']
    _ ≤ log ((a : ℝ) / b) := one_sub_inv_le_log_of_pos (div_pos hapos hbpos)
    _ ≤ _ := by rw [log_div hapos.ne' hbpos.ne']; exact le_abs_self _

/-- The open half-spacing neighborhoods of separate atoms cannot overlap.
This supplies an explicit isolation radius for a finite cutoff, not a global
support or trace result. -/
theorem unique_near_log {U t : ℝ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (haU : (a : ℝ) ≤ U) (hbU : (b : ℝ) ≤ U)
    (ht₁ : |t - log (a : ℝ)| < 1 / (2 * U))
    (ht₂ : |t - log (b : ℝ)| < 1 / (2 * U)) :
    a = b := by
  by_contra hn
  have hs := log_separation ha hb haU hbU hn
  have htri : |log (a : ℝ) - log (b : ℝ)| ≤
      |t - log (a : ℝ)| + |t - log (b : ℝ)| := by
    calc
      _ = |(log (a : ℝ) - t) + (t - log (b : ℝ))| := by ring_nf
      _ ≤ |log (a : ℝ) - t| + |t - log (b : ℝ)| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm (log (a : ℝ)) t]
  have hu : 0 < U := lt_of_lt_of_le (by exact_mod_cast ha) haU
  have he : 1 / (2 * U) + 1 / (2 * U) = 1 / U := by field_simp; norm_num
  linarith only [hs, htri, ht₁, ht₂, he]

end Curvy.PrimeLogSeparation
