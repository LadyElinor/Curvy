module

public import Curvy.ZetaGrowth
public import Curvy.ZeroTail
public import Mathlib.Analysis.Complex.JensenFormula

/-! # A two-sided zero count from Jensen's inequality -/

@[expose] public section
namespace Curvy.JensenCount

open Complex Filter Topology Metric SpectralTransform ZeroTail ZetaGrowth MeromorphicOn
open scoped ContDiff
noncomputable section

/-- Regularization preserves every analytic order inside the open strip. -/
theorem same_order {z : ℂ} (hl : 0 < z.re) (hu : z.re < 1) :
    analyticOrderAt regular z = analyticOrderAt riemannZeta z := by
  have h0 : z ≠ 0 := by intro e; simp [e] at hl
  have h1 : z ≠ 1 := by intro e; simp [e] at hu
  let u : ℂ → ℂ := fun s => (s * (s - 1))⁻¹ * (Gammaℝ s)⁻¹
  have he : riemannZeta =ᶠ[𝓝 z] regular * u := by
    filter_upwards [eventually_ne_nhds h0, eventually_ne_nhds h1] with s hs ht
    rw [riemannZeta_def_of_ne_zero hs, completedRiemannZeta_eq, Pi.mul_apply, regular]
    unfold u
    rw [show 1 - s = -(s - 1) by ring]
    have hn := sub_ne_zero.mpr ht
    rw [div_eq_mul_inv]
    field_simp
    ring
  have ha : AnalyticAt ℂ u z :=
    ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).inv
      (mul_ne_zero h0 (sub_ne_zero.mpr h1))).mul (differentiable_Gammaℝ_inv.analyticAt z)
  have hn : u z ≠ 0 := mul_ne_zero (inv_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)))
    (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hl))
  rw [analyticOrderAt_congr he, analyticOrderAt_mul (regular_diff.analyticAt z) ha,
    analyticOrderAt_eq_zero.mpr (Or.inr hn), add_zero]

theorem regular_analytic (S : Set ℂ) : AnalyticOnNhd ℂ regular S :=
  fun z _ => regular_diff.analyticAt z

theorem divisor_order (z : ZeroTail.Zero) {S : Set ℂ} (hz : z.val ∈ S) :
    (divisor regular S z.val : ℝ) = order z := by
  have hn : z.val ≠ 1 := by intro e; simpa [e] using z.property.2.2
  rw [AnalyticOnNhd.divisor_apply (regular_analytic S) hz,
    same_order z.property.2.1 z.property.2.2]
  have he := ENat.natCast_toNat (zeta_analyticOrderAt_ne_top hn)
  conv_lhs => rw [← he, ENat.map_natCast]
  simp [order, analyticOrderNatAt]

theorem count_le_divisor {T : ℝ} (ht : 1 ≤ T) :
    ∑ z ∈ below T, order z ≤
      ((∑ᶠ w, divisor regular (closedBall 0 |2 * T|) w : ℤ) : ℝ) := by
  classical
  let S := closedBall (0 : ℂ) |2 * T|
  let D := divisor regular S
  have hf : Function.HasFiniteSupport D := D.finiteSupport (isCompact_closedBall ..)
  let U := (below T).image (fun z => z.val)
  have he : ∑ z ∈ below T, order z = ((∑ w ∈ U, D w : ℤ) : ℝ) := by
    unfold U
    rw [Finset.sum_image (g := fun z : ZeroTail.Zero => z.val) (fun _ _ _ _ e => Subtype.ext e), Int.cast_sum]
    apply Finset.sum_congr rfl
    intro z hz
    apply (divisor_order z _).symm
    rw [mem_below, height] at hz
    rw [mem_closedBall, dist_zero_right]
    have h := norm_le_abs_re_add_abs_im z.val
    rw [abs_of_pos z.property.2.1] at h
    linarith [z.property.2.2, le_abs_self (2*T)]
  rw [he]
  let V := U ∪ hf.toFinset
  have hv : Function.support D ⊆ (V : Set ℂ) :=
    fun w hw => Finset.mem_union_right _ (hf.mem_toFinset.mpr hw)
  rw [finsum_eq_sum_of_support_subset D hv, Int.cast_le]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun w _ _ => AnalyticOnNhd.divisor_nonneg (regular_analytic S) w)

def countConstant := (growthRate + 9) / Real.log 2

theorem countConstant_pos : 0 < countConstant :=
  div_pos (by linarith [growthRate_pos]) (Real.log_pos (by norm_num))

/-- Two-sided count with analytic multiplicity. This gives an upper bound only. -/
theorem log_count {T : ℝ} (ht : 1 ≤ T) :
    ∑ z ∈ below T, order z ≤ (growthRate + 3 * Real.log (3*T)) * T / Real.log 2 := by
  have hp : 0 < T := by linarith
  have hr : 0 < |2 * T| := by positivity
  have hR : |2 * T| < |4 * T| := by
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    linarith
  have hl := Real.log_nonneg (show 1 ≤ 3*T by linarith)
  have hM := Real.one_le_exp (show 0 ≤ (growthRate + 3 * Real.log (3*T)) * T by
    have := growthRate_pos
    positivity)
  have h0 : regular 0 = 1 := by simp [regular]
  have h := AnalyticOnNhd.sum_divisor_le (c := 0) hr hR hM
    (regular_analytic _) (by simp [h0]) (by
      intro z hz
      rw [mem_sphere, dist_zero_right, abs_of_pos (by positivity)] at hz
      exact outer_bound ht hz.le)
  rw [h0, norm_one, div_one, Real.log_exp, show 4*T / (2*T) = 2 by field_simp; ring] at h
  exact (count_le_divisor ht).trans h

theorem quadratic_count : QuadraticCount countConstant := by
  intro T ht
  have hp : 0 < T := by linarith
  have hl := Real.log_le_sub_one_of_pos (show 0 < 3*T by positivity)
  have he : growthRate + 3 * Real.log (3*T) ≤ (growthRate + 9) * T := by
    linarith [le_mul_of_one_le_right growthRate_pos.le ht]
  refine (log_count ht).trans ?_
  unfold countConstant
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  exact (mul_le_mul_of_nonneg_right he hp.le).trans_eq (by ring)

/-- Absolute convergence and a truncation bound with no counting assumption. -/
theorem zero_sum_unconditional {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    Summable (fun z => ‖term g z‖) ∧
    Tendsto (fun R => ∑ z ∈ below R, term g z) atTop (nhds (∑' z, term g z)) ∧
    ∀ R : ℝ, 1 ≤ R →
      ‖(∑' z, term g z) - ∑ z ∈ below R, term g z‖ ≤
        8 * countConstant * StripDecay.constant g 3 / R :=
  zero_sum quadratic_count countConstant_pos.le hg hs

/-- Adapt the quadratic majorant to the current height cutoff. -/
def tailRate (R : ℝ) := (growthRate + 3 * Real.log (3*R) + 3) / Real.log 2

theorem count_above {R : ℝ} (hr : 1 ≤ R) (T : ℝ) (ht : R ≤ T) :
    ∑ z ∈ below T, order z ≤ tailRate R / R * T ^ 2 := by
  have hp : 0 < R := by linarith
  have hq : 1 ≤ T/R := (one_le_div hp).mpr ht
  have hl := Real.log_nonneg (show 1 ≤ 3*R by linarith)
  have hd : Real.log (3*T) = Real.log (3*R) + Real.log (T/R) := by
    rw [← Real.log_mul (by positivity) (ne_of_gt (by linarith : 0 < T/R)),
      show 3 * R * (T/R) = 3*T by field_simp]
  have he : growthRate + 3 * Real.log (3*T) ≤
      (growthRate + 3 * Real.log (3*R) + 3) * (T/R) := by
    rw [hd]
    have hn : 0 ≤ growthRate + 3 * Real.log (3*R) := by linarith [growthRate_pos]
    linarith [le_mul_of_one_le_right hn hq, Real.log_le_sub_one_of_pos (show 0 < T/R by linarith)]
  refine (log_count (hr.trans ht)).trans ?_
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ T))
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).trans_eq (by unfold tailRate; ring)

/-- Height truncation has error of order log(R) / R² for a fixed test. -/
theorem log_tail {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    {R : ℝ} (hr : 1 ≤ R) :
    ‖(∑' z, term g z) - ∑ z ∈ below R, term g z‖ ≤
      8 * tailRate R * StripDecay.constant g 3 / R ^ 2 := by
  classical
  have hp : 0 < R := by linarith
  have ha : 0 ≤ tailRate R / R := by
    unfold tailRate
    have := growthRate_pos
    have := Real.log_nonneg (show 1 ≤ 3*R by linarith)
    positivity
  have h := (zero_sum_unconditional hg hs).1.of_norm.hasSum
  apply le_of_tendsto ((h.sub_const (∑ z ∈ below R, term g z)).norm)
  filter_upwards [eventually_ge_atTop (below R)] with s hsub
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  refine (finite_tail_from (count_above hr) ha (StripDecay.constant_nonneg g 3)
    (StripDecay.strip_decay hg hs 3) hr le_rfl _ (fun z hz =>
      lt_of_not_ge fun he => (Finset.mem_sdiff.mp hz).2 (mem_below.mpr he))).trans_eq ?_
  ring

end
end Curvy.JensenCount
