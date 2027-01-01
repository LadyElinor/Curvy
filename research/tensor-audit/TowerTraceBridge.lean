module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Calibration
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GalCompatible
public import OAI.NumberTheory.Langlands.ArtinBasic
import OAI.NumberTheory.Langlands.URep.CylChar
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.UnitaryDualUnit

/-! Exact time/character transport on the upstream tower API. All interface
premises are explicit. There is no construction of a Curvy global space. -/

public noncomputable section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.ArithmeticIntersections
open OAI.NumberTheory.Langlands.FundamentalCurve
open OAI.NumberTheory.Langlands.FundamentalCurve.Wave
open scoped ContDiff

namespace CurvyAudit

/-- A normalized trivial Artin datum, with all primes and both trace halves. -/
@[expose] def rationalDatum : ExplicitData := ⟨fun _ => 1, 0, {0}, 0⟩

theorem rationalDatum_spec {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] :
    IsArtinExplicit (1 : Gal(K/ℚ) → ℂ) rationalDatum := by
  classical
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro p v hv j
    let := Fintype.ofFinite (v.inertia ℚ)
    simp only [rationalDatum, artinCoeff, Pi.one_apply, finsum_eq_sum_of_fintype,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.card_eq_fintype_card]
    have hn : (Fintype.card (v.inertia ℚ) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    exact (div_self hn).symm
  · intro φ c hc f
    simp [rationalDatum, ExplicitData.shiftSum]
  · intro v hv
    simp [artinCharge, rationalDatum]

/-- A general Artin-character time test is carried by the actual tower
projection. The matching hypothesis is retained for every field tested. -/
theorem towerArtinTrace [ArtinComparison] [ArtinLevelAPI] [HaveWave]
    {B : Base} [B.Valid] (T : Tower B) [T.Valid] (F : GField)
    (hm : MatchesFrob F (B.artin F).retainedᶜ (B.artin F).law)
    (ρ : UDual Gal(F/ℚ)) {h : ℝ → ℂ} (hd : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    Wave.L T.K (fun z ↦ h z.1.toAdd * ρ.char (GalCompact.artin T.K F z.2)) =
      (artinExplicit ρ.char).trace h := by
  have hl := ArtinLevelAPI.level B F
  have hwave := HaveLevelWave.level hl
  let : Wave Gal(F/ℚ) := (B.artin F).toWave
  have ht : TimeGroup.CylTest (fun z : TimeGroup Gal(F/ℚ) ↦ h z.1.toAdd * ρ.char z.2) :=
    (TimeGroup.cylTest_of_time hd hc).mul_right ρ.urep.cylSmooth_char_snd
  have ep := (HaveWave.proj hl (T.proj_artin F)).dist_eq ht
  exact ep.trans ((hwave.char ρ hd hc).trans (ArtinComparison.smooth hwave.spectrum hm ρ hd hc))

/-- Two independently supplied valid towers have the same projected
character trace when they satisfy the same Artin comparison inputs. -/
theorem towerArtinTrace_eq [ArtinComparison] [ArtinLevelAPI] [HaveWave]
    {B C : Base} [B.Valid] [C.Valid] (T : Tower B) [T.Valid] (U : Tower C) [U.Valid]
    (F : GField) (hm : MatchesFrob F (B.artin F).retainedᶜ (B.artin F).law)
    (hn : MatchesFrob F (C.artin F).retainedᶜ (C.artin F).law)
    (ρ : UDual Gal(F/ℚ)) {h : ℝ → ℂ} (hd : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    Wave.L T.K (fun z ↦ h z.1.toAdd * ρ.char (GalCompact.artin T.K F z.2)) =
    Wave.L U.K (fun z ↦ h z.1.toAdd * ρ.char (GalCompact.artin U.K F z.2)) :=
  (towerArtinTrace T F hm ρ hd hc).trans (towerArtinTrace U F hn ρ hd hc).symm

/-- The Artin-level transition preserves time and the pullback of a
character. Neither a spectral cutoff nor an eigenspace is transported here. -/
theorem levelArtinPullback [ArtinLevelAPI] [HaveLevelWave]
    (B : Base) [B.Valid] {F E : GField} (i : F ≤ E)
    (ρ : UDual Gal(F/ℚ)) {h : ℝ → ℂ} (hd : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    @Wave.L Gal(E/ℚ) _ _ _ (B.artin E).toWave
      (fun z ↦ h z.1.toAdd * ρ.char (GField.res i z.2)) =
    @Wave.L Gal(F/ℚ) _ _ _ (B.artin F).toWave
      (fun z ↦ h z.1.toAdd * ρ.char z.2) := by
  let : Wave Gal(E/ℚ) := (B.artin E).toWave
  let : Wave Gal(F/ℚ) := (B.artin F).toWave
  have ht : TimeGroup.CylTest (fun z : TimeGroup Gal(F/ℚ) ↦ h z.1.toAdd * ρ.char z.2) :=
    (TimeGroup.cylTest_of_time hd hc).mul_right ρ.urep.cylSmooth_char_snd
  exact (HaveLevelWave.transition (ArtinLevelAPI.level B E) (ArtinLevelAPI.level B F)
    (ArtinLevelAPI.transition B i)).dist_eq ht

/-- Compatible characters have identical normalized frequency measures
under an actual straight Artin-level transition. This is internal to the
upstream wave system; the character compatibility is an explicit premise. -/
theorem levelArtinFreq [ArtinLevelAPI] [HaveLevelWave]
    (B : Base) [B.Valid] {F E : GField} (i : F ≤ E)
    (ρ : UDual Gal(E/ℚ)) (σ : UDual Gal(F/ℚ))
    (hχ : ∀ g, ρ.char g = σ.char (GField.res i g)) :
    @Wave.freq Gal(E/ℚ) _ _ _ (B.artin E).toWave ρ =
      @Wave.freq Gal(F/ℚ) _ _ _ (B.artin F).toWave σ := by
  let : Wave Gal(E/ℚ) := (B.artin E).toWave
  let : Wave Gal(F/ℚ) := (B.artin F).toWave
  exact (HaveLevelWave.transition (ArtinLevelAPI.level B E) (ArtinLevelAPI.level B F)
    (ArtinLevelAPI.transition B i)).freq_eq ρ σ hχ

/-- In particular the singleton masses (with the existing upstream
normalization) agree at every real frequency. -/
theorem levelArtinMass [ArtinLevelAPI] [HaveLevelWave]
    (B : Base) [B.Valid] {F E : GField} (i : F ≤ E)
    (ρ : UDual Gal(E/ℚ)) (σ : UDual Gal(F/ℚ))
    (hχ : ∀ g, ρ.char g = σ.char (GField.res i g)) (t : ℝ) :
    (@Wave.freq Gal(E/ℚ) _ _ _ (B.artin E).toWave ρ) {t} =
      (@Wave.freq Gal(F/ℚ) _ _ _ (B.artin F).toWave σ) {t} :=
  congrArg (fun μ ↦ μ {t}) (levelArtinFreq B i ρ σ hχ)

/-- Strengthen scalar calibration by giving its entire canonical local datum,
not just the conductor, negative shifts and shift sum. -/
theorem towerRationalTrace [ArtinComparison] [ArtinLevelAPI] [HaveWave]
    {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    {h : ℝ → ℂ} (hd : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    Wave.L T.K (fun z ↦ h z.1.toAdd) = rationalDatum.trace h := by
  let F : GField := ⊥
  let e : F ≃+* ℚ := LField.botEquiv
  have hsub {K : Type} [Field K] (u v : F →+* K) : u = v := by
    have ee : u.comp e.symm.toRingHom = v.comp e.symm.toRingHom := Subsingleton.elim _ _
    apply RingHom.ext
    rintro x
    obtain ⟨x, rfl⟩ := e.symm.surjective x
    exact RingHom.congr_fun ee x
  choose w hw using FinPlace.p_surjective (K := F)
  have hmf : MatchesFrob F (B.artin F).retainedᶜ (B.artin F).law := by
    refine MatchesFrob.of_cofinite (Filter.Eventually.of_forall fun p _ ↦
      Filter.Eventually.of_forall fun σ ↦ ⟨w p, hw p, ?_⟩)
    exact DFunLike.ext _ _ (RingHom.congr_fun (hsub σ.toRingEquiv.toRingHom
      ((w p).arFrob ℚ).toRingEquiv.toRingHom))
  have ht := towerArtinTrace T F hmf (1 : UDual Gal(F/ℚ)) hd hc
  rw [UDual.char_one, rationalDatum_spec.artinExplicit_eq] at ht
  simpa only [Pi.one_apply, mul_one] using ht

end CurvyAudit
