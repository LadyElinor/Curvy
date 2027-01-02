import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Billed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.StepBound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.HeightExcess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EnergyProfile
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.Weight

/-! Bounds for a common test across a family of billed tapes.
The accounting identity is an input throughout. -/
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open _root_.MeasureTheory Filter TimeGroup Set Multiplicative Real
open scoped ENNReal NNReal

variable {F : GField} {R : Arith} {X : R.Bundle} {r w : ℝ}
  {P : Profile F.G → X.Cut} {E : (TimeGroup F.G → ℝ) → ℝ≥0∞}

/-- Test rationality at any one sufficiently small positive amplitude. -/
theorem curvyScaleTest (hb : Billed X r w P E) (hr : 0 < r)
    (f : Profile F.G) {c : ℝ≥0} (hc : 0 < c) (fit : (c • f).mass < w) :
    X.Rational (P (c • f)) ↔ E f.signal ≠ ∞ := by
  rw [← Arith.Bundle.height_finite, hb.pays _ fit]
  have he : energyHeight E w (c • f) ≠ ∞ ↔ E f.signal ≠ ∞ := by
    rw [energyHeight_ne_top_iff, Profile.signal_smul, hb.toSemienergy.profile_smul]
    constructor
    · intro h eq
      exact h (by rw [eq, ENNReal.mul_top (by positivity)])
    · intro h
      exact ENNReal.mul_ne_top (by finiteness) h
  rw [← he]
  constructor
  · intro h eq
    exact h (by rw [eq, ENNReal.mul_top (by positivity)])
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top

/-- A finite bound fixed before choosing the ambient arithmetic, bundle,
slots or energy. The step profile, multiplier, width and strip bounds are fixed. -/
theorem curvyStepBound (r w : ℝ) (hr : 0 < r) (hw : 0 < w) (C : ℝ → ℝ)
    {f : Profile F.G} (hf : f.Step) :
    ∃ b : ℝ≥0∞, b ≠ ∞ ∧ ∀ {R : Arith} {X : R.Bundle} {P : Profile F.G → X.Cut}
      {E : (TimeGroup F.G → ℝ) → ℝ≥0∞}, IsSlots X r w P →
      (∀ ℓ, 0 < ℓ → ℓ ≤ 0.54 → StripBound X r w P ℓ (C ℓ)) →
      Billed X r w P E → E f.signal ≤ b := by
  obtain ⟨c,hc,hfit⟩ := (Eventually.and (eventually_mem_nhdsWithin)
    (exists_small_scale f.mass hw)).exists
  change 0 < c at hc
  obtain ⟨e, he⟩ := step_bound r w C (hf.smul c)
  let d := ENNReal.ofReal r * (c : ℝ≥0∞)^2
  have dn : d ≠ 0 := by unfold d; positivity
  have dt : d ≠ ∞ := by unfold d; finiteness
  refine ⟨(- (e : EReal)).toENNReal / d, ?_, ?_⟩
  · exact ENNReal.div_ne_top (by simp) dn
  intro R X P E hs hC hb
  apply (ENNReal.le_div_iff_mul_le (.inl dn) (.inl dt)).mpr
  have hbound : X.height (P (c • f)) ≤ (- (e : EReal)).toENNReal :=
    EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (he hs hC))
  rw [hb.pays _ (by rwa [Profile.mass_smul]), energyHeight,
    Profile.signal_smul, hb.toSemienergy.profile_smul] at hbound
  unfold d
  rw [mul_comm, mul_assoc]
  apply le_trans _ hbound
  gcongr
  exact le_add_self

noncomputable def capTest (F : GField) (u : ℝ) : TimeGroup F.G → ℝ :=
  fun z => (Icc 0 u).indicator (fun x => exp (x / 2)) z.1.toAdd

/-- The closed test and the slab differ only at the left endpoint. -/
theorem curvyEndpoint (h : Semienergy E) (u : ℝ) :
    E (capTest F u) = E (Profile.slab 0 u 1 : Profile F.G).signal := by
  let s : Set (TimeGroup F.G) := (toAdd ⁻¹' Icc 0 u) ×ˢ univ
  have hs : IsCompact s := (show IsCompact (Icc 0 u) from isCompact_Icc).prod isCompact_univ
  let f := Profile.strip hs.measurableSet hs.closure 1
  let g : Profile F.G := Profile.slab 0 u 1
  have he : f.signal.toFun = capTest F u := by
    ext z
    rw [Profile.signal_apply]
    change _ * s.indicator (fun _ => (1:ℝ)) z = _
    simp [s, capTest, indicator]
  rw [← he]
  apply h.congr_ae f.signal.isSignal f.signal.nonneg g.signal.isSignal g.signal.nonneg
  filter_upwards [preserving_toAdd.comp measurePreserving_fst |>.quasiMeasurePreserving.ae
      (show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff])] with z hz
  change z.1.toAdd ≠ 0 at hz
  rw [Profile.signal_apply, Profile.signal_apply]
  change _ * s.indicator (fun _ => (1:ℝ)) z = _ * (rect 0 u univ).indicator (fun _ => max (1:ℝ) 0) z
  simp [s, rect, indicator, hz.symm, lt_iff_le_and_ne]

theorem curvyUniformCap (F : GField) (r w : ℝ) (hr : 0 < r) (hw : 0 < w)
    (C : ℝ → ℝ) (u : ℝ) :
    ∃ b : ℝ≥0∞, b ≠ ∞ ∧ ∀ {R : Arith} {X : R.Bundle} {P : Profile F.G → X.Cut}
      {E : (TimeGroup F.G → ℝ) → ℝ≥0∞}, IsSlots X r w P →
      (∀ ℓ, 0 < ℓ → ℓ ≤ 0.54 → StripBound X r w P ℓ (C ℓ)) →
      Billed X r w P E → E (capTest F u) ≤ b := by
  obtain ⟨b, hb, hall⟩ := curvyStepBound r w hr hw C
    (f := (Profile.slab 0 u 1 : Profile F.G)) (Profile.step_bar ..)
  refine ⟨b, hb, ?_⟩
  intro R X P E hs hC h
  rw [curvyEndpoint h.toSemienergy]
  exact hall hs hC h

#print axioms curvyScaleTest
#print axioms curvyStepBound
#print axioms curvyEndpoint
#print axioms curvyUniformCap

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
