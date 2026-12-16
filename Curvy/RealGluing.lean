module

public import Curvy.RealStationary

/-! # The two exterior equations fix the real scale

The same entire input and nonzero entire output must work at both ends.
For a normalized rotation-invariant product this forces the scale, hence
Fourier self-duality. No integrability hypothesis is needed.
-/

@[expose] public section
namespace Curvy.RealStationary
open Filter Topology MeasureTheory Geometry Descent Complex Set
open scoped Real
noncomputable section

def Glues (D : Levels) (f : ℝ → ℝ) : Prop :=
  ∃ a b : E, b ≠ 0 ∧ Section D f a b

variable {D : Levels} {f : ℝ → ℝ} {a b : E}

theorem nonzero_right (hb : b ≠ 0) : ∃ s : ℂ, 2 < s.re ∧ b.val s ≠ 0 := by
  by_contra! h
  apply hb
  apply Subtype.ext
  have hf : AnalyticOnNhd ℂ b.val univ := fun s _ => (diff b).analyticAt s
  have hg : AnalyticOnNhd ℂ (0:E).val univ := fun s _ => (diff (0:E)).analyticAt s
  apply hf.eq_of_eventuallyEq hg (z₀ := (3:ℂ))
  filter_upwards [continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 2 < (3 : ℂ).re by norm_num))] with s hs
  exact h s hs

theorem width_pos {w : ℝ} (hw : ∀ x, f x = Real.exp (-w*x^2))
    (hb : b ≠ 0) (h : Section D f a b) : 0 < w := by
  obtain ⟨s, hs, he⟩ := nonzero_right hb
  have hi : IntegrableOn (fun x : ℝ => (x:ℂ)^(s/2-1) • (f (Real.sqrt x) : ℂ)) (Ioi 0) := by
    by_contra hn
    have hz : factor f s = 0 := integral_undef hn
    exact he (by rw [h.1 s (by linarith), hz, zero_mul, mul_zero])
  by_contra! hn
  have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioi 1) := by
    apply (hi.mono_set (Ioi_subset_Ioi zero_le_one)).norm.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 1 < x at hx
    rw [norm_one, norm_smul, norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x), hw,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply one_le_mul_of_one_le_of_one_le
    · apply Real.one_le_rpow hx.le
      simp
      linarith
    · exact Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hn) (sq_nonneg _))
  simp [integrableOn_const_iff, Real.volume_Ioi] at hc

def dilation (c : ℝ) (hc : 0 < c) : E :=
  ⟨fun z => (c:ℂ)^(-(z/2)), show Differentiable ℂ _ from
    (differentiable_id.div_const (2:ℂ)).neg.const_cpow (Or.inl (ofReal_ne_zero.mpr hc.ne'))⟩

theorem scaled_factor {c : ℝ} (hc : 0 < c)
    (hw : ∀ x, f x = Real.exp (-(π*c)*x^2)) (s : ℂ) :
    factor f s = (dilation c hc).val s * gaussian s := by
  have e := mellin_comp_mul_left (fun x : ℝ => (Real.exp (-π*x):ℂ)) (s/2) hc
  refine Eq.trans ?_ e
  unfold factor mellin
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [hw, Real.sq_sqrt (le_of_lt (show 0 < x from hx)), neg_mul, neg_mul, mul_assoc]

/-- A common output makes the two entire multipliers agree. -/
theorem symmetric_of_section {u : E} (hb : b ≠ 0)
    (hr : Right D (u*a) b) (hl : Left D (mirror u*a) b) : u = mirror u := by
  obtain ⟨z, hz, he⟩ := nonzero_right hb
  have hk := (left_iff D _ _).mp hl
  have hn : a.val z ≠ 0 := by
    intro e
    apply he
    rw [hr z (by linarith)]
    change u.val z * a.val z * _ = 0
    rw [e, mul_zero, zero_mul]
  obtain ⟨x, hx, ex⟩ := (right_graph D _ _).mp hr
  obtain ⟨y, hy, ey⟩ := (right_graph D _ _).mp hk
  have hxy := theta_cancel (ex.symm.trans ey)
  apply cancel_entire hn
  rw [mul_comm a, mul_comm a, hx, hy, hxy]

theorem reflection_scale {c : ℝ} (hc : 0 < c)
    (h : dilation c hc = mirror (dilation c hc)) : c = 1 := by
  have he := congrArg (fun u : E => u.val 0) h
  change (c:ℂ)^(-(0/2:ℂ)) = (c:ℂ)^(-((1-0)/2:ℂ)) at he
  rw [zero_div, neg_zero, cpow_zero, sub_zero] at he
  have hf : (c:ℂ)⁻¹ = 1 := by
    rw [← cpow_neg_one, show (-1:ℂ) = -(1/2)+ -(1/2) by norm_num,
      cpow_add _ _ (ofReal_ne_zero.mpr hc.ne'), ← he, one_mul]
  exact ofReal_injective (by rw [ofReal_one]; exact inv_eq_one.mp hf)

/-- All positive widths work on the right if no left equation is imposed. -/
theorem right_only (D : Levels) {c : ℝ} (hc : 0 < c)
    (hw : ∀ x, f x = Real.exp (-(π*c)*x^2)) :
    ∃ b : E, b ≠ 0 ∧ ∀ s : ℂ, 1 < s.re →
      b.val s = poles.val s * (factor f s * ∏' p, forwardFactor D s p) := by
  refine ⟨dilation c hc * relation, ?_, ?_⟩
  · intro h
    have e := congrArg (fun u : E => u.val 0) h
    change (c:ℂ)^(-(0/2:ℂ)) * symbol 0 = 0 at e
    simp [symbol] at e
  · intro s hs
    rw [scaled_factor hc hw]
    change (dilation c hc).val s * symbol s = _
    rw [← clear_poles D hs, poles_apply, rightValue]
    ring

theorem glues_iff (D : Levels) (hd : Differentiable ℝ f) (h0 : f 0 = 1)
    (hr : Rotates f) : Glues D f ↔ f = standard := by
  constructor
  · rintro ⟨a,b,hb,h⟩
    obtain ⟨w, hw⟩ := shape hd h0 hr
    let c := w/π
    have hc : 0 < c := div_pos (width_pos hw hb h) Real.pi_pos
    have hw' : ∀ x, f x = Real.exp (-(π*c)*x^2) := by
      rwa [show π*c = w from mul_div_cancel₀ _ Real.pi_ne_zero]
    have hR : Right D (dilation c hc*a) b := by
      intro s hs
      rw [h.1 s hs, scaled_factor hc hw', rightValue]
      change _ = (dilation c hc).val s * a.val s * _
      ring
    have hL : Left D (mirror (dilation c hc)*a) b := by
      intro s hs
      rw [h.2 s hs, scaled_factor hc hw', leftValue]
      change _ = (dilation c hc).val (1-s) * a.val s * _
      ring
    have he := reflection_scale hc (symmetric_of_section hb hR hL)
    funext x
    rw [hw', he, mul_one]
    rfl
  · rintro rfl
    refine ⟨poles, relation, ?_, (section_graph D standard_stationary ..).mpr
      ((section_iff D ..).mp ((normalized_unique D relation).mpr rfl))⟩
    intro e
    have h := congrArg (fun a : E => a.val 0) e
    change symbol 0 = 0 at h
    simp [symbol] at h

/-- Fourier duality and exclusion of the extra spectral point are conclusions. -/
theorem consequences (hd : Differentiable ℝ f) (h0 : f 0 = 1)
    (hr : Rotates f) (hg : Glues D f) :
    Stationary f ∧ factor f = gaussian ∧ factor f 2 ≠ otherGaussian 2 := by
  rw [(glues_iff D hd h0 hr).mp hg]
  exact ⟨standard_stationary, selected standard_stationary, excludes_twist standard_stationary⟩

end
end Curvy.RealStationary
