import EarlyPrice
import EarlyLine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.PriceClosureEarly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectrum.ZetaMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Aurora
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Scout
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.FirstTests
import OAI.NumberTheory.Langlands.Win.WinRoomProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.EnergizationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveHorizonFrob

/- Keep the arithmetic witness discarded by First.aurora. The machine,
   regular base and one pairing are still inputs. -/
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Arith Price
open scoped ENNReal NNReal

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
    {B : Base} [B.Regular] [B.R.Full] {n : ℕ} {m : o.Axes} {W : o.Width}

theorem curvyWitness (h : M.Medium) (hm : 0 < m.ρ) (hw : 0 < W.w)
    (hp : M.Paired B n m W) :
    ∃ (Y : B.R.Bundle) (E : Reed (T.K n) Y.Cut)
      (P : ScorePair (M.Slab (T.K n) m W) Y.Cut) (U : (TimeGroup (T.K n).G → ℝ) → ℝ≥0∞),
      Relay E P (B.pal (T.K n)) ∧ 0 < P.ratio * m.r (T.K n) ∧
      Billed Y (P.ratio * m.r (T.K n)) W.w E.slot U ∧
      IsSpectralEnergy U (ramPrimes (T.K n)) (frobLaw (T.K n)) ∧
      ∀ f : Profile (T.K n).G, f.Step → U f.signal ≠ ∞ := by
  have := scoutTheory
  have := Price.firstTests
  have := Win.roomAPI
  have := Arith.HaveCanSpec.proved
  have := Arith.HaveTiltTrick.proved
  have := Arith.haveGroupingKit
  have := Arith.EvalRank.proved
  have := epochTheory
  have := Packet.energization
  have := haveHorizonFrob
  have : B.R.Ambient := ambient
  obtain ⟨Y,E,P,r⟩ := hp.relay h hm hw
  have hg := standardGood (B := B) (T.K n)
  have p := r.preprice hg (ScoutTheory.distantGap h)
  have hr := r.full.toValid.r_pos
  obtain ⟨U,hb,he⟩ := p.spectrum_billing hg hr hw
  exact ⟨Y,E,P,U,r,hr,hb,he,fun _ hf => hb.finite_step p.preliminary hr hw hf⟩

/-- All step profiles and all fitting scales for the same arithmetic realization. -/
theorem curvySamples (h : M.Medium) (hm : 0 < m.ρ) (hw : 0 < W.w)
    (hp : M.Paired B n m W) :
    ∃ (Y : B.R.Bundle) (E : Reed (T.K n) Y.Cut)
      (P : ScorePair (M.Slab (T.K n) m W) Y.Cut), Relay E P (B.pal (T.K n)) ∧
      ∀ (f : Profile (T.K n).G), f.Step → ∀ c : ℝ≥0, 0 < c → (c • f).mass < W.w →
      let v := curvyReading Y (P.ratio * m.r (T.K n)) W.w E.slot f c
      v ≠ ∞ ∧ v = spectralEnergy (modeMeasure (ramPrimes (T.K n)) (frobLaw (T.K n)))
        (fun z => (f.signal z : ℂ)) ∧
      ∀ (D : Finset (UDual (T.K n).G)) (Tm : UDual (T.K n).G → Finset ℝ), (∀ ρ ∈ D, ∀ t ∈ Tm ρ, t ∈
        (modeMeasure (ramPrimes (T.K n)) (frobLaw (T.K n)) ρ).support) →
        curvyBudget curvyFloor (fun z => (f.signal z : ℂ)) D Tm ≤ v := by
  have := modesTheory.{0}
  obtain ⟨Y,E,P,U,r,hr,hb,he,hf⟩ := curvyWitness h hm hw hp
  refine ⟨Y,E,P,r,fun f step c hc fit => ?_⟩
  have e := curvyRead hb hr f hc fit
  exact ⟨ne_of_eq_of_ne e (hf f step), e.trans (he.eq_spectralEnergy f.signal.isSignal f.signal.nonneg),
    curvyBound hb he hr f hc fit⟩

/-- The very same arithmetic realization bounds the order-weighted
    scalar sum for every finite set, including nonzero off-support samples. -/
theorem curvyScalar (h : M.Medium) (hm : 0 < m.ρ) (hw : 0 < W.w)
    (hp : M.Paired B n m W) :
    ∃ (Y : B.R.Bundle) (E : Reed (T.K n) Y.Cut)
      (P : ScorePair (M.Slab (T.K n) m W) Y.Cut), Relay E P (B.pal (T.K n)) ∧
      ∀ (f : Profile (T.K n).G), f.Step → ∀ c : ℝ≥0, 0 < c → (c • f).mass < W.w →
      let v := curvyReading Y (P.ratio * m.r (T.K n)) W.w E.slot f c
      v ≠ ∞ ∧ (∀ s, curvyLineCost (fun z => (f.signal z : ℂ)) s ≤ v) ∧
      ∀ (D : Finset (UDual (T.K n).G)) (Tm : UDual (T.K n).G → Finset ℝ),
        (∀ ρ ∈ D, ∀ t ∈ Tm ρ, t ∈
          (modeMeasure (ramPrimes (T.K n)) (frobLaw (T.K n)) ρ).support) →
        curvyBudget curvyFloor (fun z => (f.signal z : ℂ)) D Tm ≤ v := by
  obtain ⟨Y,E,P,r,test⟩ := curvySamples h hm hw hp
  refine ⟨Y,E,P,r,fun f step c hc fit => ?_⟩
  obtain ⟨fin, eq, bound⟩ := test f step c hc fit
  exact ⟨fin, fun s => (curvyLine_le (earlyTheory.spectrum h hm hw hp) _ s).trans_eq eq.symm,
    bound⟩

#print axioms curvyWitness
#print axioms curvySamples
#print axioms curvyScalar
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
