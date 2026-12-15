module

public import Curvy.PrimeOrders.Height

/-! # Rational logarithm certificates for switching the two covers -/

@[expose] public section
namespace Curvy.PrimeOrders
open Real ThreeSites

private theorem lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y + 1 - y/x ≤ log x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  linarith

theorem log455 : -0.788 < log 0.455 := by
  refine lt_of_lt_of_le ?_ (lower (by norm_num : (0:ℝ)<0.455)
    (by norm_num : (0:ℝ)<3^2/(2^2*5)))
  rw [log_div (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num),
    log_pow,log_pow]
  push_cast
  linarith [log_three_gt_d9,log_two_lt_d9,log_five_lt_d9]

theorem log545 : -0.608 < log (1-0.455) := by
  refine lt_of_lt_of_le ?_ (lower (by norm_num : (0:ℝ)<1-0.455)
    (by norm_num : (0:ℝ)<3^3/(2*5^2)))
  rw [log_div (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num),
    log_pow,log_pow]
  push_cast
  linarith [log_three_gt_d9,log_two_lt_d9,log_five_lt_d9]

theorem log56 : -0.18233 < log (1-1/6) := by
  rw [show (1:ℝ)-1/6 = 5/(2*3) by norm_num,log_div (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num)]
  linarith [log_five_gt_d9,log_two_lt_d9,log_three_lt_d9]

theorem log536 : -1.97409 < log (5/36) := by
  rw [show (36:ℝ) = (2*3)^2 by norm_num,log_div (by norm_num) (by norm_num),
    log_pow,log_mul (by norm_num) (by norm_num)]
  push_cast
  linarith [log_five_gt_d9,log_two_lt_d9,log_three_lt_d9]

variable {t : Triple}

theorem near_sizes (h : ratio t ≤ 0.455) : t.H - 0.608 < L t.b := by
  rw [log_b]
  linarith [log545.trans_le (log_le_log (by norm_num) (sub_le_sub_left h 1))]

theorem far_sizes (h : 0.455 ≤ ratio t) : t.H - 0.788 < L t.a := by
  rw [log_a]
  linarith [log455.trans_le (log_le_log (by norm_num) h)]

theorem half_sizes (hs : t.a ≤ t.b) : t.H - log 2 ≤ L t.b := by
  have h : (2:ℝ)⁻¹ ≤ 1-ratio t := by linarith [(ratio_bounds t hs).2]
  have hg := log_le_log (by norm_num) h
  rw [log_inv] at hg
  rw [log_b]
  linarith

theorem small_sizes (h : ratio t ≤ 1/6) : t.H - 0.18233 < L t.b := by
  rw [log_b]
  linarith [log56.trans_le (log_le_log (by norm_num) (sub_le_sub_left h 1))]

theorem large_sizes (hs : t.a ≤ t.b) (h : 1/6 ≤ ratio t) :
    2*t.H - 1.97409 < L t.a + L t.b := by
  obtain ⟨h₀,h₁⟩ := ratio_bounds t hs
  have hp : 0 < 1 - ratio t := by linarith
  have hm : (5:ℝ)/36 ≤ ratio t*(1-ratio t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 5/6-ratio t by linarith)]
  have hg := log536.trans_le (log_le_log (by norm_num) hm)
  rw [log_mul h₀.ne' hp.ne'] at hg
  rw [log_a,log_b]
  linarith

end Curvy.PrimeOrders
