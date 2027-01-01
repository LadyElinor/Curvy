module
public import TowerTraceBridge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Finish
public import OAI.NumberTheory.Langlands.FundamentalCurve.Global
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveTransition

/-! Separate the actual calibrated trace from the unbuilt closure proofs
that supply its upstream transfer, analytic and ambient input instances. -/

public noncomputable section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.ArithmeticIntersections
open OAI.NumberTheory.Langlands.FundamentalCurve
open scoped ContDiff

namespace CurvyAudit

/-- The canonical rational datum fixes the origin normalization on exactly the
upstream bump. The three tower interfaces remain hypotheses. -/
theorem towerCanonicalCalibrated [ArtinComparison] [ArtinLevelAPI] [HaveWave]
    {B : Base} [B.Valid] (T : Tower B) [T.Valid] : Reg.Calibrated T.K := by
  unfold Reg.Calibrated
  rw [towerRationalTrace T Reg.bump_smooth Reg.bump_hasCompactSupport]
  apply Reg.trace_bump
  · rfl
  · intro f
    simp [rationalDatum, ExplicitData.shiftSum]

/-- Decompose the level-wave and tower-wave premises using the upstream
constructors. The height transfer, modes, wave theory, ambient and second
countability instances remain explicit, together with Artin comparison. -/
theorem towerArtinTrace_from_transfer [ArtinComparison] [ArtinLevelAPI]
    [HaveTapeTransfer] [Arith.HaveTiltTrick] [ModesTheory.{0}] [WaveTheory.{0}] [HaveSC]
    {B : Base} [B.Valid] (T : Tower B) [T.Valid] (F : GField)
    (hm : MatchesFrob F (B.artin F).retainedᶜ (B.artin F).law)
    (ρ : UDual Gal(F/ℚ)) {h : ℝ → ℂ} (hd : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    Wave.L T.K (fun z ↦ h z.1.toAdd * ρ.char (GalCompact.artin T.K F z.2)) =
      (artinExplicit ρ.char).trace h := by
  let : HaveLevelWave := haveLevelWave_of
  let : HaveWave := haveWave_of
  exact towerArtinTrace T F hm ρ hd hc

end CurvyAudit
