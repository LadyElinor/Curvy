module

public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # A polynomial bound on disks in the right half-plane

Subtract the continuous term from Abel summation before continuing.
The Mellin transform of the bounded fractional part is regular for Re s > 0
when evaluated at -s.
-/

@[expose] public section
namespace Curvy.Counting
open Filter Topology Set MeasureTheory Complex Asymptotics
noncomputable section

private def frac (x : ℝ) := ((x:ℂ) - ⌊x⌋₊)
private def tail := (Ioi (1:ℝ)).indicator frac

private theorem frac_le {x : ℝ} (hx : 0 ≤ x) : ‖frac x‖ ≤ 1 := by
  have h := Nat.floor_le hx
  rw [frac, ← ofReal_natCast, ← ofReal_sub, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h)]
  linarith [Nat.lt_floor_add_one x]

private theorem tail_le (x : ℝ) : ‖tail x‖ ≤ 1 := by
  by_cases h : x ∈ Ioi (1:ℝ)
  · rw [tail, indicator_of_mem h]; exact frac_le (zero_le_one.trans (le_of_lt h))
  simp [tail,h]

private theorem frac_meas : Measurable frac :=
  continuous_ofReal.measurable.sub ((measurable_of_countable (fun n : ℕ => (n:ℂ))).comp
    Nat.measurable_floor)

private theorem tail_meas : Measurable tail := frac_meas.indicator measurableSet_Ioi

private theorem tail_diff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin tail) (-s) := by
  have hi : LocallyIntegrableOn tail (Ioi 0) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((continuous_const (y := (1:ℝ))).locallyIntegrable.mono tail_meas.aestronglyMeasurable
        (Eventually.of_forall fun x => by simpa using tail_le x))
  refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re-1) hi ?_
    (by simp [hs]) ?_ (by simp)
  · exact isBigO_of_le _ fun x => by simpa using tail_le x
  · apply IsBigO.of_bound 1
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1))] with x hx
    simp [tail,not_lt.mpr hx.le]

private theorem tail_eq (s : ℂ) :
    mellin tail (-s) = ∫ x in Ioi (1:ℝ), frac x * (x:ℂ)^(-(s+1)) := by
  have he (x : ℝ) : (x:ℂ)^(-s-1) • tail x =
      (Ioi (1:ℝ)).indicator (fun y => frac y * (y:ℂ)^(-(s+1))) x := by
    by_cases hx : x ∈ Ioi (1:ℝ)
    · rw [tail,indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul, mul_comm, ← neg_add']
    simp [tail,hx]
  simp only [mellin, he, setIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi zero_le_one)]

private theorem tail_dom {s : ℂ} (_hs : 0 < s.re) :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioi 1), ‖frac x * (x:ℂ)^(-(s+1))‖ ≤ x^(-(s.re+1)) := by
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with x hx
  have h : 0 < x := zero_lt_one.trans hx
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos h, neg_re,add_re,one_re]
  exact mul_le_of_le_one_left (by positivity) (frac_le h.le)

private theorem tail_init {s : ℂ} (hs : 1 < s.re) :
    riemannZeta₀ s = 1 - s * mellin tail (-s) := by
  have hn : s ≠ 1 := by intro h; simp [h] at hs
  have hj := integrableOn_Ioi_rpow_of_lt (show -(s.re+1) < -1 by linarith) zero_lt_one
  have hi : IntegrableOn (fun x : ℝ => frac x * (x:ℂ)^(-(s+1))) (Ioi 1) :=
    Integrable.mono' hj (frac_meas.aestronglyMeasurable.mul (integrableOn_Ioi_cpow_of_lt
      (by simp; linarith : (-(s+1)).re < -1) zero_lt_one).aestronglyMeasurable) (tail_dom (zero_lt_one.trans hs))
  have hq : (-s).re < -1 := by simp [hs]
  have hO : (fun n => ∑ k ∈ Finset.Icc 1 n, ‖(1 : ℕ → ℂ) k‖) =O[atTop]
      fun n => (n:ℝ)^(1:ℝ) := by
    apply isBigO_of_le
    intro n
    simp [Nat.card_Icc]
  have h := LSeries_eq_mul_integral' (1 : ℕ → ℂ) zero_le_one hs hO
  rw [LSeries_one_eq_riemannZeta hs] at h
  have he : riemannZeta s = s * ((∫ x in Ioi (1:ℝ), (x:ℂ)^(-s)) - mellin tail (-s)) := by
    rw [h,tail_eq,← integral_sub (integrableOn_Ioi_cpow_of_lt hq zero_lt_one) hi]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
    have e : (x:ℂ)^(-s) = (x:ℂ)^(-(s+1)) * x := by
      rw [show -s = -(s+1)+1 by ring, cpow_add _ _ hx0, cpow_one]
    simp only [Pi.one_apply,Finset.sum_const,Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul,mul_one,frac]
    rw [e]; ring
  rw [integral_Ioi_cpow_of_lt hq zero_lt_one, ofReal_one,one_cpow,
    show -s+1 = -(s-1) by ring,riemannZeta_eq_inv_sub_add hn] at he
  have hne := sub_ne_zero.mpr hn
  rw [neg_div_neg_eq] at he
  field_simp at he
  apply mul_left_cancel₀ hne
  linear_combination he

private theorem fractional_formula {s : ℂ} (hs : 0 < s.re) (hn : s ≠ 1) :
    riemannZeta s = (s-1)⁻¹ + (1 - s * mellin tail (-s)) := by
  let U := {z : ℂ | 0 < z.re}
  have op : IsOpen U := isOpen_lt continuous_const continuous_re
  have co : Convex ℝ U := convex_halfSpace_gt reLm.isLinear 0
  have ha : AnalyticOnNhd ℂ (fun z : ℂ => 1-z*mellin tail (-z)) U := by
    apply DifferentiableOn.analyticOnNhd _ op
    exact fun z hz => ((differentiableAt_const (1:ℂ)).sub
      (differentiableAt_id.mul ((tail_diff hz).comp z differentiableAt_id.neg))).differentiableWithinAt
  rw [riemannZeta_eq_inv_sub_add hn]
  congr 1
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => differentiable_riemannZeta₀.analyticAt z) ha co.isPreconnected
    (show (2:ℂ) ∈ U by norm_num [U]) ?_ hs
  filter_upwards [continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < (2:ℂ).re by norm_num))] with z hz
  exact tail_init hz

theorem zeta_growth {s : ℂ} (hs : 1/4 ≤ s.re) (ht : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 2 + 4 * ‖s‖ := by
  have hp : 0 < s.re := by linarith
  have hn : s ≠ 1 := by intro e; norm_num [e] at ht
  have hd : 1 ≤ ‖s-1‖ := by
    have h := abs_im_le_norm (s-1)
    simp only [sub_im,one_im,sub_zero] at h
    exact ht.trans h
  have hq : -(s.re+1) < -1 := by linarith
  have hi : ‖mellin tail (-s)‖ ≤ 4 := by
    rw [tail_eq]
    apply (norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt hq zero_lt_one)
      (tail_dom hp)).trans
    rw [integral_Ioi_rpow_of_lt hq zero_lt_one,Real.one_rpow,
      show -(s.re+1)+1 = -s.re by ring,neg_div_neg_eq,div_le_iff₀ hp]
    linarith
  rw [fractional_formula hp hn]
  apply (norm_add_le ..).trans
  rw [norm_inv]
  have hv := inv_le_one_of_one_le₀ hd
  have h := norm_sub_le (1:ℂ) (s*mellin tail (-s))
  rw [norm_one, norm_mul] at h
  nlinarith [norm_nonneg s]

end
end Curvy.Counting
