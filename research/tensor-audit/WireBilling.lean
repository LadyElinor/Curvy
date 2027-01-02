import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveHorizonFrob
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Billed
import HorizonChange

/-! Supply the arithmetic horizon instance while leaving the epoch and
energization interfaces explicit. -/
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory
open scoped ENNReal

/-- Derive the punctured law by removing finitely many terms from the full
one. The comparison is independent of how inertia is handled at those terms. -/
theorem curvyPuncture (F : GField) :
    HorizonLaw ((ramPrimes F)ᶜ.indicator (frobLaw F)) := by
  have h := haveHorizonFrob
  apply (curvyHorizonChange (ν := frobLaw F) (μ := (ramPrimes F)ᶜ.indicator (frobLaw F))
    (h.finite F) ?_).mp (h.law F)
  intro p hp
  exact (Set.indicator_of_mem (show p ∈ (ramPrimes F)ᶜ from hp) _).symm

namespace Price

theorem curvyBilling {R : Arith} [R.Ambient] [R.GroupingKit]
    [EpochTheory] [Packet.Energization] {F : GField} {A : Palette R F}
    {X : R.Bundle} {r w : ℝ} {P : Profile F.G → X.Cut}
    (h : Preliminary A X r w P) (hg : A.Good) (hr : 0 < r) (hw : 0 < w) :
    ∃ E, Billed X r w P E ∧ IsEnergy E ∧ HasEnergyCap E := by
  let := haveHorizonFrob
  exact h.billing hg hr hw

#print axioms curvyPuncture
#print axioms curvyBilling

end Price
end OAI.NumberTheory.Langlands.ArithmeticIntersections
