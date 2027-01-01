module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.StageTransfer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EnergyProfile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAlignment

/-! Exact normalized anchor prices, their scope, and conditional transfer
through the actual stage-alignment and phase-finalization proofs. -/

public noncomputable section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.ArithmeticIntersections
open OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped ENNReal NNReal
open OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace CurvyAudit

section Affine
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {H K : ℝ → Profile G → ℝ≥0∞}
variable {E F : (TimeGroup G → ℝ) → ℝ≥0∞}

/-- Subtract the finite affine term, even if the energy is infinite. -/
theorem energy_at_width (h : HasAffineHeight H E) {f : Profile G} {w : ℝ}
    (fit : f.mass < w) :
    H w f - ENNReal.ofReal ((w - f.mass) * f.moment) = E f.signal := by
  rw [h f w fit, energyHeight, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]

/-- Equality at one common admissible width is exactly energy equality
for that profile; neither equal slopes nor equality below mass suffices. -/
theorem height_eq_iff_energy (h : HasAffineHeight H E) (k : HasAffineHeight K F)
    {f : Profile G} {w : ℝ} (fit : f.mass < w) :
    H w f = K w f ↔ E f.signal = F f.signal := by
  rw [h f w fit, k f w fit, energyHeight, energyHeight,
    ENNReal.add_right_inj ENNReal.ofReal_ne_top]

/-- A pair of admissible but different widths may be compared only after
removing the affine term at each width, not by comparing raw prices. -/
theorem height_cross_width (h : HasAffineHeight H E) (k : HasAffineHeight K F)
    {f : Profile G} {u w : ℝ} (hu : f.mass < u) (hw : f.mass < w) :
    H u f + ENNReal.ofReal ((w - f.mass) * f.moment) =
      K w f + ENNReal.ofReal ((u - f.mass) * f.moment) ↔
      E f.signal = F f.signal := by
  rw [h f u hu, k f w hw, energyHeight, energyHeight]
  rw [add_right_comm, add_right_comm
    (ENNReal.ofReal ((w - f.mass) * f.moment)), add_comm
    (ENNReal.ofReal ((w - f.mass) * f.moment))
    (ENNReal.ofReal ((u - f.mass) * f.moment))]
  exact ENNReal.add_right_inj (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.ofReal_ne_top⟩)

/-- Profilewise anchor comparison permits different widths per profile. -/
theorem energy_eq_of_profile_anchors (h : HasAffineHeight H E)
    (k : HasAffineHeight K F)
    (anchor : ∀ f : Profile G, ∃ w > f.mass, H w f = K w f) :
    ∀ f : Profile G, E f.signal = F f.signal := by
  intro f
  obtain ⟨w, hw, eq⟩ := anchor f
  exact (height_eq_iff_energy h k hw).mp eq

/-- At a single positive fixed width, equality on ALL subcritical profiles
suffices, provided both energy laws have the actual quadratic homogeneity.
Shrinking the profile is not sampling finitely many profiles. -/
theorem energy_eq_of_fixed_anchor (h : HasHeightLaw H E) (k : HasHeightLaw K F)
    {u : ℝ} (hu : 0 < u)
    (anchor : ∀ f : Profile G, f.mass < u → H u f = K u f) :
    ∀ f : Profile G, E f.signal = F f.signal := by
  intro f
  let c : ℝ≥0 := ⟨u / (f.mass + u), (div_pos hu (add_pos_of_nonneg_of_pos f.mass_nonneg hu)).le⟩
  have cp : (0 : ℝ) < c := div_pos hu (add_pos_of_nonneg_of_pos f.mass_nonneg hu)
  have fit : (c • f).mass < u := by
    rw [Profile.mass_smul]
    change u / (f.mass + u) * f.mass < u
    rw [div_mul_eq_mul_div, div_lt_iff₀ (add_pos_of_nonneg_of_pos f.mass_nonneg hu)]
    nlinarith
  have e := (height_eq_iff_energy h.affine k.affine fit).mp (anchor _ fit)
  rw [Profile.signal_smul,
    h.semienergy.profile_smul, k.semienergy.profile_smul] at e
  exact (ENNReal.mul_right_inj (a := (c : ℝ≥0∞)^2)
    (by simp [NNReal.coe_pos.mp cp |>.ne']) (by finiteness)).mp e

/-- A normalized fixed-width comparison under homogeneity transports price
at every admissible width. It says nothing below the mass threshold. -/
theorem heights_eq_of_fixed_anchor (h : HasHeightLaw H E) (k : HasHeightLaw K F)
    {u : ℝ} (hu : 0 < u)
    (anchor : ∀ f : Profile G, f.mass < u → H u f = K u f)
    (f : Profile G) (w : ℝ) (fit : f.mass < w) : H w f = K w f :=
  (height_eq_iff_energy h.affine k.affine fit).mpr (energy_eq_of_fixed_anchor h k hu anchor f)

/-- Finite normalized height errors can be propagated without a width
factor; this explicitly excludes top so that toReal cannot hide infinity. -/
theorem finite_height_error (h : HasAffineHeight H E) (k : HasAffineHeight K F)
    {f : Profile G} {w : ℝ} (fit : f.mass < w)
    (hf : H w f ≠ ∞) (kf : K w f ≠ ∞) :
    |(H w f).toReal - (K w f).toReal| =
      |(E f.signal).toReal - (F f.signal).toReal| := by
  rw [h f w fit, energyHeight] at hf
  rw [k f w fit, energyHeight] at kf
  rw [h f w fit, k f w fit, energyHeight, energyHeight,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mp hf).2,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mp kf).2]
  ring_nf

/-- A scaled finite anchor discrepancy is multiplied by c². Exact anchor
agreement transfers, but an approximate comparison loses a factor 1/c²
when it is divided back to the original profile. -/
theorem scaled_height_error (h : HasHeightLaw H E) (k : HasHeightLaw K F)
    {f : Profile G} {u : ℝ} (c : ℝ≥0) (fit : (c • f).mass < u)
    (hf : H u (c • f) ≠ ∞) (kf : K u (c • f) ≠ ∞) :
    |(H u (c • f)).toReal - (K u (c • f)).toReal| =
      (c : ℝ)^2 * |(E f.signal).toReal - (F f.signal).toReal| := by
  rw [finite_height_error h.affine k.affine fit hf kf, Profile.signal_smul,
    h.semienergy.profile_smul, k.semienergy.profile_smul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, ← mul_sub,
    abs_mul, abs_of_nonneg (sq_nonneg _)]

end Affine

/-- An elementary warning about replacing the whole anchor source by two
coordinate tests. These are quadratic forms, not asserted height laws. -/
theorem coordinate_anchor_blind :
    (∀ x : ℝ, (x + 0)^2 = x^2 + (0 : ℝ)^2) ∧
    (∀ y : ℝ, (0 + y)^2 = (0 : ℝ)^2 + y^2) ∧
    ((1 : ℝ) + 1)^2 ≠ (1 : ℝ)^2 + (1 : ℝ)^2 := by
  norm_num

section Phase
variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]
variable {l : t.Label G} {m : PrimeMotion P G}
variable [HaveTapeRank] [HaveTapeRow] [R.Excess]

/-- Actual canonicalization and finalization, starting with a height law
rather than assuming a HaveTapeTransfer instance. -/
theorem phase_from_height (v : l.Phase m)
    {E : (TimeGroup G → ℝ) → ℝ≥0∞} (law : HasHeightLaw l.source.height E) :
    HasHeightLaw l.source.height l.energy ∧
      IsSpectralEnergy l.energy m.retainedᶜ m.law ∧
      ∀ f : Profile G, l.energy f.signal ≠ ∞ ↔ l.Regular f :=
  Tape.Label.finalize_phase v (Tape.Label.canonical v law)

omit [HaveTapeRow] [R.Excess] in
/-- The chosen energy is invariant on profile signals. Off the positive
signal cone the upstream epsilon choice need not be unique. -/
theorem canonical_energy_eq (v : l.Phase m)
    {E : (TimeGroup G → ℝ) → ℝ≥0∞} (law : HasHeightLaw l.source.height E)
    (f : Profile G) : l.energy f.signal = E f.signal := by
  obtain ⟨w, hw⟩ := exists_gt f.mass
  exact (height_eq_iff_energy (Tape.Label.canonical v law).affine law.affine hw).mp rfl

/-- Regularity is calibrated by the normalized actual source height at
every admissible width, not by a local return coefficient. -/
theorem regular_iff_height (v : l.Phase m)
    {E : (TimeGroup G → ℝ) → ℝ≥0∞} (law : HasHeightLaw l.source.height E)
    {f : Profile G} {w : ℝ} (fit : f.mass < w) :
    l.Regular f ↔ l.source.height w f ≠ ∞ := by
  have result := phase_from_height v law
  exact ((result.2.2 f).symm).trans
    ((result.1.affine.ne_top_iff fit).symm)

/-- The actual stage-alignment proof plus phase finalization. The stage,
its indiscernibility and equality of normalized prices on the whole
anchor slot remain explicit inputs. -/
theorem phase_from_stage_anchor [HaveTapeSource] [KernelAPI] [RecoveryTheory.{0}]
    [Energization] (v : l.Phase m) {S : Space} (T : Stage G ℝ S) (ind : T.Indisc)
    (p : Pack) (price : ∀ (f : Profile G),
      l.source.height p.size f = ENNReal.ofReal p.size *
        T.gauge 0 (T.slot p (Finsupp.single 0 f))) :
    HasHeightLaw l.source.height l.energy ∧
      IsSpectralEnergy l.energy m.retainedᶜ m.law ∧
      ∀ f : Profile G, l.energy f.signal ≠ ∞ ↔ l.Regular f :=
  Tape.Label.finalize_phase v (v.align T ind p price).toHasHeightLaw

end Phase
end CurvyAudit
