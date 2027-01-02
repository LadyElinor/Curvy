import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.Height
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith Packet

variable {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
variable {l : t.Label G} {m : PrimeMotion P G}

theorem curvyPhaseSpectrum (v : l.Phase m) :
    HasAffineHeight l.source.height l.energy ∧ IsSpectrum m.retainedᶜ m.law := by
  let := HaveTapeTransfer.proved
  let := modesTheory.{0}
  exact ⟨v.transfer_height.2.1, v.spectral_energy.spectrum⟩

#print axioms curvyPhaseSpectrum
end OAI.NumberTheory.Langlands.ArithmeticIntersections
