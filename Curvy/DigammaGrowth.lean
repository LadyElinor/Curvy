module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-! # Linear growth from a beta integral difference -/

@[expose] public section
namespace Curvy.DigammaGrowth

open Complex Filter Topology Set
noncomputable section

theorem power_bound {s : ℂ} (hs : 2 ≤ s.re) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    ‖(x : ℂ) ^ (s - 1) - 1‖ ≤ ‖s - 1‖ * (1 - x) := by
  let f := fun t : ℝ => (t : ℂ) ^ (s - 1)
  let d := fun t : ℝ => (s - 1) * (t : ℂ) ^ (s - 1 - 1)
  have hd : ∀ t ∈ Icc x 1, HasDerivWithinAt f (d t) (Icc x 1) t := by
    intro t ht
    have h : HasDerivAt (fun z : ℂ => z ^ (s - 1)) (d t) (t : ℂ) := by
      simpa [d] using (hasDerivAt_id' (t : ℂ)).cpow_const (c := s - 1)
        (Or.inl (show 0 < (t : ℂ).re from hx.1.trans_le ht.1))
    exact h.comp_ofReal.hasDerivWithinAt
  have hb : ∀ t ∈ Ico x 1, ‖d t‖ ≤ ‖s - 1‖ := by
    intro t ht
    have hp := hx.1.trans_le ht.1
    unfold d
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hp]
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact Real.rpow_le_one hp.le ht.2.le (by simp; linarith)
  simpa [f, norm_sub_rev (1 : ℂ)] using
    norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 ⟨hx.2, le_rfl⟩

theorem beta_difference {s t : ℂ} (hs : 2 ≤ s.re) (ht : 0 < t.re) :
    ‖betaIntegral s t - 1 / t‖ ≤ ‖s - 1‖ := by
  rw [← betaIntegral_eval_one_right ht, betaIntegral_symm 1 t, betaIntegral, betaIntegral,
    ← intervalIntegral.integral_sub (betaIntegral_convergent (by linarith : 0 < s.re) ht)
      (betaIntegral_convergent (by simp : 0 < (1 : ℂ).re) ht)]
  conv_rhs => rw [← mul_one ‖s - 1‖, show (1 : ℝ) = |1 - 0| by norm_num]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le zero_le_one] at hx
  simp only [sub_self, cpow_zero, ← sub_mul, norm_mul]
  rcases hx.2.eq_or_lt with rfl | hx1
  · simp
  have hp := sub_pos.mpr hx1
  rw [← ofReal_one, ← ofReal_sub, norm_cpow_eq_rpow_re_of_pos hp]
  refine (mul_le_mul_of_nonneg_right (power_bound hs hx) (by positivity : 0 ≤ (1 - x) ^ (t - 1).re)).trans ?_
  rw [mul_assoc, mul_comm (1 - x), ← Real.rpow_add_one hp.ne', sub_re, one_re, sub_add_cancel]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one hp.le (by linarith [hx.1]) ht.le)

private theorem avoid {s : ℂ} (hs : 0 < s.re) : ∀ n : ℕ, s ≠ -(n : ℂ) := by
  intro n e
  rw [e] at hs
  simp at hs
  exact (Nat.cast_nonneg n).not_gt hs

theorem beta_limit {s : ℂ} (hp : 0 < s.re) :
    Tendsto (fun t : ℝ => betaIntegral s t - 1 / (t : ℂ)) (𝓝[>] 0)
      (𝓝 (digamma 1 - digamma s)) := by
  have hn := Gamma_ne_zero_of_re_pos hp
  let F := fun t : ℂ => Gamma s * Gamma (t + 1) / Gamma (s + t)
  have h0 : F 0 = 1 := by simp [F, hn]
  have hd : HasDerivAt F (digamma 1 - digamma s) 0 := by
    have h1 := (differentiableAt_Gamma 1 (avoid (by simp))).hasDerivAt
    have h2 := (differentiableAt_Gamma s (avoid hp)).hasDerivAt
    have ha := (show HasDerivAt Gamma (deriv Gamma 1) ((0 : ℂ) + 1) by simpa using h1).comp 0
      ((hasDerivAt_id' (0 : ℂ)).add_const 1)
    have hb := (show HasDerivAt Gamma (deriv Gamma s) (s + 0) by simpa using h2).comp 0
      ((hasDerivAt_id' (0 : ℂ)).const_add s)
    have h := (ha.const_mul (Gamma s)).div hb (by simpa using hn)
    convert h using 1
    · rfl
    simp [digamma_def, logDeriv_apply]
    field_simp
  have hr : HasDerivAt (fun t : ℝ => F t) (digamma 1 - digamma s) 0 :=
    (show HasDerivAt F (digamma 1 - digamma s) ((0 : ℝ) : ℂ) by simpa using hd).comp_ofReal
  apply (hr.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < (t : ℂ).re := ht
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
  have he : F t = (t : ℂ) * betaIntegral s t := by
    have hst := Gamma_ne_zero_of_re_pos (s := s + t) (by rw [add_re]; positivity)
    unfold F
    rw [Gamma_add_one _ ht0, mul_left_comm, Gamma_mul_Gamma_eq_betaIntegral hp ht']
    field_simp
  rw [zero_add, ofReal_zero, h0, he, real_smul, ofReal_inv,
    show (t : ℂ)⁻¹ * ((t : ℂ) * betaIntegral s t - 1) = betaIntegral s t - 1 / t by field_simp]

theorem digamma_difference {s : ℂ} (hs : 2 ≤ s.re) :
    ‖digamma 1 - digamma s‖ ≤ ‖s - 1‖ := by
  apply le_of_tendsto (beta_limit (by linarith : 0 < s.re)).norm
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact beta_difference hs ht

theorem digamma_bound {z : ℂ} (hz : 1 / 4 ≤ z.re) :
    ‖digamma z‖ ≤ ‖digamma 1‖ + ‖z‖ + 9 := by
  have hp : 0 < z.re := by linarith
  have hp' : 0 < (z + 1).re := by simp; linarith
  have inv : ∀ w : ℂ, 1 / 4 ≤ w.re → ‖w⁻¹‖ ≤ 4 := by
    intro w hw
    rw [norm_inv]
    have h := hw.trans (re_le_norm w)
    exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  have h := digamma_difference (s := z + 1 + 1) (by simp; linarith)
  rw [norm_sub_rev, add_sub_cancel_right] at h
  have he : digamma z = (digamma (z + 1 + 1) - digamma 1) + digamma 1 -
      (z + 1)⁻¹ - z⁻¹ := by
    rw [digamma_apply_add_one _ (avoid hp'), digamma_apply_add_one _ (avoid hp)]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) (inv z hz)).trans ?_
  refine (add_le_add_left (add_le_add (norm_add_le _ _) (inv (z+1) (by simp; linarith))) _).trans ?_
  linarith [norm_add_le z 1, norm_one (α := ℂ)]

end
end Curvy.DigammaGrowth
