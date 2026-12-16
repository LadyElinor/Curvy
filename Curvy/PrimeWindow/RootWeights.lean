module

public import Curvy.PrimeWindow.Cubes

/-! # Summing a square-root main term over the first n layers of (n³)!

A telescoping comparison gives the exact constant 2. A pointwise
asymptotic at infinity transfers to the layer sum because the smallest
argument n² tends to infinity with the cap.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Finset Real Filter Topology
noncomputable section

def layerSum (f : ℝ → ℝ) (n : ℕ) := ∑ j ∈ Ioc 0 n, f ((n:ℝ)^3/j)

private theorem root_sandwich (n : ℕ) :
    2 * (√((n:ℝ)+1) - 1) ≤ ∑ j ∈ Ioc 0 n, (√(j:ℝ))⁻¹ ∧
    (∑ j ∈ Ioc 0 n, (√(j:ℝ))⁻¹) ≤ 2 * √(n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n),Nat.cast_succ]
    have hp : 0 < √((n:ℝ)+1) := by positivity
    have he : 2 * (√((n:ℝ)+1+1) - √((n:ℝ)+1)) ≤ (√((n:ℝ)+1))⁻¹ := by
      rw [← one_div,le_div_iff₀ hp]
      nlinarith [sq_sqrt (by positivity : (0:ℝ) ≤ n+1),
        sq_sqrt (by positivity : (0:ℝ) ≤ n+1+1),
        sq_nonneg (√((n:ℝ)+1+1) - √((n:ℝ)+1))]
    have he' : (√((n:ℝ)+1))⁻¹ ≤ 2 * (√((n:ℝ)+1) - √(n:ℝ)) := by
      rw [← one_div,div_le_iff₀ hp]
      nlinarith [sq_sqrt (by positivity : (0:ℝ) ≤ n+1),
        sq_sqrt (Nat.cast_nonneg (α := ℝ) n),sq_nonneg (√((n:ℝ)+1) - √(n:ℝ))]
    constructor <;> linarith

theorem root_bounds (n : ℕ) :
    2*(n:ℝ)^2 - 2*n*√(n:ℝ) ≤ layerSum sqrt n ∧ layerSum sqrt n ≤ 2*(n:ℝ)^2 := by
  have he : layerSum sqrt n = n*√(n:ℝ) * ∑ j ∈ Ioc 0 n, (√(j:ℝ))⁻¹ := by
    rw [layerSum,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [sqrt_div (by positivity),pow_succ,sqrt_mul (by positivity),sqrt_sq (by positivity),
      div_eq_mul_inv]
  rw [he]
  obtain ⟨hl,hu⟩ := root_sandwich n
  have hl' : 2 * (√(n:ℝ) - 1) ≤ ∑ j ∈ Ioc 0 n, (√(j:ℝ))⁻¹ := by
    linarith [sqrt_le_sqrt (by linarith : (n:ℝ) ≤ n+1)]
  have h0 : (0:ℝ) ≤ n*√(n:ℝ) := by positivity
  have h := congrArg (fun x : ℝ => (n:ℝ) * x) (sq_sqrt (Nat.cast_nonneg (α := ℝ) n))
  constructor <;> linarith [mul_le_mul_of_nonneg_left hl' h0,mul_le_mul_of_nonneg_left hu h0]

theorem root_limit :
    Tendsto (fun n : ℕ => layerSum sqrt n / (n:ℝ)^2) atTop (𝓝 2) := by
  have h := (tendsto_const_nhds (x := (2:ℝ))).div_atTop
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hl : Tendsto (fun n : ℕ => 2 - 2 / √(n:ℝ)) atTop (𝓝 2) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := (2:ℝ))).sub h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)]
    apply le_trans _ (root_bounds n).1
    have he : 2 / √(n:ℝ) * (n:ℝ)^2 = 2*n*√(n:ℝ) := by
      rw [div_mul_eq_mul_div,div_eq_iff (by positivity),mul_assoc,mul_self_sqrt hp.le]
      ring
    rw [sub_mul,he]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).mpr (root_bounds n).2

theorem cube_argument {n j : ℕ} (hj : j ∈ Ioc 0 n) :
    (n:ℝ)^2 ≤ (n:ℝ)^3/j := by
  obtain ⟨hp,hle⟩ := mem_Ioc.mp hj
  rw [le_div_iff₀ (by positivity : 0 < (j:ℝ)),pow_succ (n:ℝ) 2]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (sq_nonneg _)

/-- The result applies separately to the full prime-power correction
and to the square terms alone. -/
theorem transfer_root {f : ℝ → ℝ}
    (hf : Tendsto (fun t => f t / √t) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => layerSum f n / (n:ℝ)^2) atTop (𝓝 2) := by
  have hz : Tendsto (fun n : ℕ => (layerSum f n - layerSum sqrt n) / (n:ℝ)^2)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    obtain ⟨B,hB⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp hf (ε/3) (by positivity))
    filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually_ge_atTop B]
      with n hn hbn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < (n:ℝ) := by linarith
    have hb : |layerSum f n - layerSum sqrt n| ≤ (ε/3) * layerSum sqrt n := by
      rw [layerSum,layerSum,← sum_sub_distrib,mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j hj => ?_))
      have ht := cube_argument hj
      have ht' : 0 < √((n:ℝ)^3/j) := sqrt_pos.mpr ((sq_pos_of_pos hp).trans_le ht)
      have h := hB _ ((show B ≤ (n:ℝ)^2 by nlinarith).trans ht)
      rw [Real.dist_eq,div_sub_one ht'.ne',abs_div,abs_of_pos ht'] at h
      exact (div_lt_iff₀ ht').mp h |>.le
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (sq_pos_of_pos hp),
      div_lt_iff₀ (sq_pos_of_pos hp)]
    exact hb.trans_lt ((mul_le_mul_of_nonneg_left (root_bounds n).2
      (by positivity : 0 ≤ ε/3)).trans_lt (by nlinarith [mul_pos he (sq_pos_of_pos hp)]))
  simpa only [← add_div,sub_add_cancel,zero_add] using hz.add root_limit

end
end Curvy.PrimeWindow
