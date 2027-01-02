import EarlyBudget
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Billed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EnergyProfile
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.Profile.Mass

/- Recover a quadratic energy from a single scaled height. Work in ENNReal,
   so cancellation requires finite nonzero factors even when the energy is infinite. -/
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open scoped ENNReal NNReal
variable {R : Arith} {F : GField} {X : R.Bundle} {r w : ℝ}
    {P : Profile F.G → X.Cut} {U : (TimeGroup F.G → ℝ) → ℝ≥0∞}

def curvyReading (X : R.Bundle) (r w : ℝ) (P : Profile F.G → X.Cut)
    (f : Profile F.G) (c : ℝ≥0) : ℝ≥0∞ :=
  (X.height (P (c • f)) / ENNReal.ofReal r -
    ENNReal.ofReal ((w - (c • f).mass) * (c • f).moment)) / (c : ℝ≥0∞)^2

theorem curvyCancel {a : ℝ≥0∞} (ha : a ≠ 0) (ht : a ≠ ∞) (x : ℝ≥0∞) :
    a * x / a = x := by
  apply (ENNReal.mul_right_inj ha ht).mp
  exact ENNReal.mul_div_cancel ha ht

theorem curvyRead (hb : Price.Billed X r w P U) (hr : 0 < r)
    (f : Profile F.G) {c : ℝ≥0} (hc : 0 < c) (fit : (c • f).mass < w) :
    curvyReading X r w P f c = U f.signal := by
  rw [curvyReading, hb.pays _ fit, curvyCancel (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top, energyHeight, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top,
    Profile.signal_smul, Profile.coe_smul, hb.smul f.signal.isSignal f.signal.nonneg]
  exact curvyCancel (by positivity) (by finiteness) _

theorem curvyBound [ModesTheory.{0}] (hb : Price.Billed X r w P U)
    (he : IsSpectralEnergy U (ramPrimes F) (frobLaw F)) (hr : 0 < r)
    (f : Profile F.G) {c : ℝ≥0} (hc : 0 < c) (fit : (c • f).mass < w)
    (D : Finset (UDual F.G)) (T : UDual F.G → Finset ℝ)
    (ht : ∀ ρ ∈ D, ∀ t ∈ T ρ, t ∈ (modeMeasure (ramPrimes F) (frobLaw F) ρ).support) :
    curvyBudget curvyFloor (fun z => (f.signal z : ℂ)) D T ≤ curvyReading X r w P f c := by
  rw [curvyRead hb hr f hc fit, he.eq_spectralEnergy f.signal.isSignal f.signal.nonneg]
  exact curvyBudget_le _ _ _ _ fun ρ hρ t hT => curvyMass he.spectrum ρ t (ht ρ hρ t hT)

#print axioms curvyCancel
#print axioms curvyRead
#print axioms curvyBound
end OAI.NumberTheory.Langlands.ArithmeticIntersections
