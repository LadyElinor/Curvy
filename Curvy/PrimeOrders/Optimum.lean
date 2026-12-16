module

public import Curvy.PrimeOrders.Isolated
import Mathlib.Tactic.FieldSimp

/-! # Exact optimizing weights on X

For m ≥ 3, use c = m and d = m-1. The short and long flag charges
are the logarithms of the lengths from the metric in §3. Both optimal
weights have their breakpoints strictly inside [1,4]. The upper bound
is for the isolated expression with these data, not for all local tests.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.Isolated

open Real

def short := log 2 / 2 - log 3 / 4
def long := log 2 / 2 + log 3 / 4
def scale (S : ℝ) := exp (-S/2)
def radius (m : ℝ) := √(m^2-1)
def weight (S m : ℝ) := scale S * radius m / 2
def value (S m : ℝ) := (scale S * radius m - m/2) / (3/2)

theorem scale_short : scale short ^ 8 = 3/4 := by
  rw [scale,← exp_nat_mul,short]
  push_cast
  rw [show 8 * (-(log 2 / 2 - log 3 / 4) / 2) = log 3 - 2*log 2 by ring,
    exp_sub,exp_log (by norm_num),two_mul,exp_add,exp_log (by norm_num)]
  norm_num

theorem scale_long : scale long ^ 8 = 1/12 := by
  rw [scale,← exp_nat_mul,long]
  push_cast
  rw [show 8 * (-(log 2 / 2 + log 3 / 4) / 2) = -(log 3 + 2*log 2) by ring,
    exp_neg,exp_add,exp_log (by norm_num),two_mul,exp_add,exp_log (by norm_num)]
  norm_num

theorem short_range : 0.9646786299 < scale short ∧ scale short < 0.9646786300 := by
  have hs : 0 ≤ scale short := (exp_pos _).le
  rw [← pow_lt_pow_iff_left₀ (by norm_num) hs (by decide : 8 ≠ 0),
      ← pow_lt_pow_iff_left₀ hs (by norm_num) (by decide : 8 ≠ 0),scale_short]
  norm_num

theorem long_range : 0.7329972482 < scale long ∧ scale long < 0.7329972483 := by
  have hs : 0 ≤ scale long := (exp_pos _).le
  rw [← pow_lt_pow_iff_left₀ (by norm_num) hs (by decide : 8 ≠ 0),
      ← pow_lt_pow_iff_left₀ hs (by norm_num) (by decide : 8 ≠ 0),scale_long]
  norm_num

variable {m S : ℝ}

theorem scale_range (h : S = short ∨ S = long) :
    0.73 < scale S ∧ scale S < 1 := by
  rcases h with rfl|rfl
  · constructor <;> linarith [short_range.1,short_range.2]
  · constructor <;> linarith [long_range.1,long_range.2]

theorem radius_sq (hm : 3 ≤ m) : radius m ^ 2 = m^2-1 :=
  sq_sqrt (by nlinarith)

theorem radius_pos (hm : 3 ≤ m) : 0 < radius m :=
  sqrt_pos.2 (by nlinarith)

/-- The optimizer uses an admissible weight and two interior knots. -/
theorem interior (hm : 3 ≤ m) (h : S = short ∨ S = long) :
    (m+1)/4 < weight S m ∧ weight S m < m/2 := by
  obtain ⟨hl,hr⟩ := scale_range h
  have hp := radius_pos hm
  have hs := radius_sq hm
  have h₀ : 0.73*radius m > (m+1)/2 := by
    by_contra! h'
    have := mul_self_le_mul_self (by positivity) h'
    nlinarith [mul_nonneg (show 0 ≤ m-3 by linarith) (show 0 ≤ m+1 by linarith)]
  have h₁ : radius m < m := by nlinarith
  unfold weight
  constructor
  · linarith [mul_lt_mul_of_pos_right hl hp]
  · linarith [mul_lt_mul_of_pos_right hr hp]

private theorem balance (hm : 3 ≤ m) (h : S = short ∨ S = long) :
    log ((m-1)/weight S m) + log ((m+1)/weight S m) - log 4 = S := by
  have hw : 0 < weight S m := by linarith [(interior hm h).1]
  have ha : 0 < m-1 := by linarith
  have hb : 0 < m+1 := by linarith
  have hs : 0 < scale S := exp_pos _
  have eq : (m-1)/weight S m * ((m+1)/weight S m) / 4 = (scale S ^ 2)⁻¹ := by
    have hr := radius_pos hm
    unfold weight
    field_simp
    nlinarith [radius_sq hm]
  rw [← log_mul (div_pos ha hw).ne' (div_pos hb hw).ne',
    ← log_div (mul_pos (div_pos ha hw) (div_pos hb hw)).ne' (by norm_num),
    eq,log_inv,log_pow,scale,log_exp]
  push_cast
  ring

/-- The maximum of the isolated two-layer test, with the contact and
derivative floor prescribed. Both statements range over actual integrals. -/
theorem optimum (hm : 3 ≤ m) (h : S = short ∨ S = long) :
    gain S m (m-1) (weight S m) = value S m ∧
    ∀ w : ℝ, gain S m (m-1) w ≤ value S m := by
  obtain ⟨hl,hu⟩ := interior hm h
  have hw : 0 < weight S m := by linarith
  have hx : 1 ≤ (m-1)/weight S m := (le_div_iff₀ hw).mpr (by linarith)
  have hxy : (m-1)/weight S m ≤ (m+1)/weight S m :=
    div_le_div_of_nonneg_right (by linarith) hw.le
  have hy : (m+1)/weight S m ≤ 4 := (div_le_iff₀ hw).mpr (by linarith)
  have b := support (c:=m) (d:=m-1) hx hxy hy (balance hm h)
  have eq : ((m-1)/((m-1)/weight S m)+(2*m-(m-1))/((m+1)/weight S m)-m/2) /
      (3/2) = value S m := by
    have ha : m-1 ≠ 0 := by linarith
    have hb : m+1 ≠ 0 := by linarith
    rw [show 2*m-(m-1) = m+1 by ring,div_div_eq_mul_div (m-1) (m-1),
      div_div_eq_mul_div (m+1) (m+1),
      mul_div_cancel_left₀ _ ha,mul_div_cancel_left₀ _ hb]
    unfold weight value
    ring
  rw [← eq]
  refine ⟨(b _).2 hw.le (mul_div_cancel₀ _ hw.ne') ?_,fun w => (b w).1⟩
  rw [mul_div_cancel₀ _ hw.ne']
  ring

end Curvy.PrimeOrders.Isolated
end
