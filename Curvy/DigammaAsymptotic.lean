module

public import Curvy.DigammaGrowth
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # A logarithmic approximation to the digamma function

A beta-integral comparison at horizontal translates fixes the integration
constant. The recurrence then propagates the estimate back to the strip.
-/

@[expose] public section
namespace Curvy.DigammaGrowth
open Filter Topology Set Complex MeasureTheory
noncomputable section

private theorem beta_shift {s t : ℂ} (hs : 2 ≤ s.re) (ht : 0 < t.re) (n : ℕ) :
    ‖betaIntegral (s+n) t - betaIntegral (1+n) t‖ ≤ ‖s-1‖ / (n+1 : ℝ) := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  rw [betaIntegral, betaIntegral,
    ← intervalIntegral.integral_sub (betaIntegral_convergent (by simp; linarith : 0 < (s+n).re) ht)
      (betaIntegral_convergent (by simp; positivity : 0 < (1+(n:ℂ)).re) ht)]
  have hu : ‖s-1‖ / (n+1 : ℝ) = ∫ x : ℝ in 0..1, ‖s-1‖ * x^n := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; simp [div_eq_mul_inv]
  rw [hu]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
    ((show Continuous (fun x : ℝ => ‖s-1‖ * x^n) by fun_prop).intervalIntegrable ..)
  filter_upwards with x hx
  rcases hx.2.eq_or_lt with he | he
  · subst x
    simp
  have h := sub_pos.mpr he
  have hxpos : 0 < x := hx.1
  have hx0 : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.1.ne'
  rw [show s + (n:ℂ) - 1 = s - 1 + n by ring, cpow_add _ _ hx0,
    show 1 + (n:ℂ) - 1 = n by ring, cpow_natCast,
    ← sub_mul, ← sub_one_mul, norm_mul, norm_mul, norm_pow, norm_real,
    Real.norm_eq_abs, abs_of_pos hx.1, ← ofReal_one, ← ofReal_sub,
    norm_cpow_eq_rpow_re_of_pos h, ofReal_one]
  calc
    _ ≤ ‖s-1‖ * (1-x) * x^n * (1-x)^(t-1).re := by gcongr; exact power_bound hs hx
    _ = ‖s-1‖ * x^n * (1-x)^t.re := by
      rw [show (t-1).re = t.re-1 by simp, Real.rpow_sub_one h.ne']
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (Real.rpow_le_one h.le (by linarith [hx.1]) ht.le)

theorem shift_bound {s : ℂ} (hs : 2 ≤ s.re) (n : ℕ) :
    ‖digamma (n+1) - digamma (s+n)‖ ≤ ‖s-1‖ / (n+1 : ℝ) := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have h := (beta_limit (by simp; linarith : 0 < (s+n).re)).sub
    (beta_limit (by simp; positivity : 0 < (1+(n:ℂ)).re))
  rw [add_comm (n:ℂ)]
  simp only [sub_sub_sub_cancel_left] at h
  apply le_of_tendsto h.norm
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [sub_sub_sub_cancel_right]
  exact beta_shift (t := t) hs ht n

private theorem shift_limit {s : ℂ} (hs : 2 ≤ s.re) :
    Tendsto (fun n : ℕ => (digamma (s+n)).re - Real.log ‖s+n‖) atTop (𝓝 0) := by
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (fun n : ℕ => (digamma (n+1) - digamma (s+n)).re) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => (abs_re_le_norm _).trans (shift_bound hs n))
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 hn)
  have hq : Tendsto (fun n : ℕ => ‖s+n‖ / (n:ℝ)) atTop (𝓝 1) := by
    have hh : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • s + 1) atTop (𝓝 (1:ℂ)) := by
      simpa using (hn.inv_tendsto_atTop.smul_const s).add_const (1:ℂ)
    have he := hh.norm
    rw [norm_one] at he
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn'
    rw [div_eq_inv_mul, ← Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
      ← norm_smul, smul_add]
    simp [real_smul, hn'.ne']
  have hl := hq.log one_ne_zero
  rw [Real.log_one] at hl
  have h := ((Real.tendsto_harmonic_sub_log.sub_const Real.eulerMascheroniConstant).sub hd).sub hl
  simp only [sub_self] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have hp : 0 < (s+(n:ℂ)).re := by simp; have := Nat.cast_nonneg (α := ℝ) n; linarith
  rw [Real.log_div (norm_ne_zero_iff.mpr (ne_zero_of_re_pos hp)) (by positivity),
    digamma_nat_add_one, sub_re, sub_re, ofReal_re]
  simp only [ratCast_re]
  ring

private def err (s : ℂ) := (digamma s).re - Real.log ‖s‖

private theorem step {s : ℂ} (hs : 0 < s.re) (hy : 1 ≤ |s.im|) :
    |err s - err (s+1)| ≤ 8 / (s.re + |s.im|) - 8 / (s.re + |s.im| + 1) := by
  let u := s.re + |s.im|
  have hu : 1 ≤ u := by unfold u; linarith
  have hp : 0 < u := by linarith
  let F := fun t : ℝ => log (s+t) - (t:ℂ) / s
  let d := fun t : ℝ => (s+t)⁻¹ - s⁻¹
  have pos (t : ℝ) (ht : 0 ≤ t) : 0 < (s+t).re := by simp; linarith
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt F (d t) (Icc 0 1) t := by
    intro t ht
    have h := (((hasDerivAt_id' (t:ℂ)).const_add s).clog
      (mem_slitPlane_iff.mpr (.inl (pos t ht.1)))).sub ((hasDerivAt_id' (t:ℂ)).div_const s)
    simpa only [F,d,one_div,Pi.sub_def] using h.comp_ofReal.hasDerivWithinAt
  have hb : ∀ t ∈ Ico (0:ℝ) 1, ‖d t‖ ≤ 4 / u^2 := by
    intro t ht
    have h₁ : u ≤ 2*‖s‖ := by unfold u; linarith [re_le_norm s, abs_im_le_norm s]
    have h₂ : u ≤ 2*‖s+t‖ := by
      have h := re_le_norm (s+t)
      have h' := abs_im_le_norm (s+t)
      simp only [add_re, add_im, ofReal_re, ofReal_im, add_zero] at h h'
      unfold u; linarith [ht.1]
    have h₃ := mul_le_mul h₁ h₂ hp.le (by positivity)
    have hr := ne_zero_of_re_pos (pos t ht.1)
    have hn := ne_zero_of_re_pos hs
    unfold d
    rw [show (s+t)⁻¹ - s⁻¹ = -(t:ℂ) / (s*(s+t)) by field_simp; ring,
        norm_div,norm_neg,norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,norm_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right ht.2.le (sq_nonneg u)]
  have h := (abs_re_le_norm _).trans
    (norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 ⟨zero_le_one,le_rfl⟩)
  have hn (m : ℕ) : s ≠ -m := by intro e; rw [e] at hs; simp at hs; linarith [Nat.cast_nonneg (α := ℝ) m]
  have he : err s - err (s+1) = (F 1 - F 0).re := by
    simp only [err,F,digamma_apply_add_one s hn,ofReal_one,ofReal_zero,zero_div,
      sub_zero,add_zero,sub_re,add_re,one_div,log_re]
    ring
  rw [he]
  apply h.trans
  change 4/u^2 * (1-0) ≤ 8/u - 8/(u+1)
  field_simp
  linarith

theorem log_estimate {s : ℂ} (hs : 0 < s.re) (hy : 1 ≤ |s.im|) :
    |(digamma s).re - Real.log ‖s‖| ≤ 8 / |s.im| := by
  have hb (n : ℕ) :
      |err s - err (s+n)| ≤ 8/(s.re+|s.im|) - 8/(s.re+|s.im|+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := step (s := s+n) (by simp; positivity) (by simpa using hy)
      simp only [add_im,natCast_im,add_zero,add_re,natCast_re] at h
      simp only [Nat.cast_succ, ← add_assoc]
      apply (abs_sub_le _ (err (s+n)) _).trans
      refine (add_le_add ih h).trans ?_
      rw [show s.re + (n:ℝ) + |s.im| = s.re + |s.im| + n by ring]
      exact le_of_eq (by ring)
  have hl : Tendsto (fun n : ℕ => err (s+2+n)) atTop (𝓝 0) :=
    shift_limit (by simp; linarith)
  have hh := (hl.const_sub (err s)).abs
  rw [sub_zero] at hh
  apply le_of_tendsto hh
  filter_upwards with n
  have h := hb (2+n)
  rw [Nat.cast_add, Nat.cast_ofNat, ← add_assoc] at h
  refine (h.trans (sub_le_self _ (by positivity))).trans ?_
  have : 0 < |s.im| := by linarith
  gcongr; linarith

end
end Curvy.DigammaGrowth
