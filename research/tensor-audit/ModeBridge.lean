module
public import RecurrenceBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeSpectral

/-! The spectral expansion here comes from the supplied IsSpectrum witness.
    This application constructs neither the witness nor an analytic datum. -/

public section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.ArithmeticIntersections
open MeasureTheory Set
open scoped ContDiff

namespace CurvyAudit

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {D : ExplicitData}

theorem modePositiveAgreement (hs : IsSpectrum S h) (ρ : UDual G)
    (ha : D.IsAnalytic)
    (positive : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ Ioi 0 → D.trace f = modeWave S h ρ f) :
    ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      D.trace f = modeWave S h ρ f :=
  positiveAgreement (hs.modeWave_isSpectral ρ) ha positive

theorem modeNoPointShift (hs : IsSpectrum S h) (ρ : UDual G)
    (ha : D.IsAnalytic) {c : ℂ}
    (shift : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      D.trace f - modeWave S h ρ f = c * f 0) : c = 0 :=
  noPointShift (hs.modeWave_isSpectral ρ) ha shift

end CurvyAudit
