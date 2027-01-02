import EpochCertified
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SeamsMap

/-! An obstruction to a slot-preserving nominal embedding. The maps need
no gauge axiom. Both stages must carry the full certificate. -/
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Langlands Packet
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {S V : Space} {T : Stage G ℝ S} {U : Stage G ℝ V}
    {h k : ℝ → Profile G → ℝ≥0∞} {E D : (TimeGroup G → ℝ) → ℝ≥0∞}

/-- Preserve energy on every profile signal, including non-Jordan profiles. -/
theorem curvyNominal (he : T.Energized h E) (hc : Certificate T.slots.number h E)
    (be : U.Energized k D) (bc : Certificate U.slots.number k D)
    (e : S.NomEmb V) (hs : T.slots.map e.toHom = U.slots) (f : Profile G) :
    E f.signal = D f.signal := by
  have hn : U.slots.number = T.slots.number := by rw [← hs, Slots.number_map]
  rw [← curvyRelax he hc, ← curvyRelax be bc, hn]

/-- A single discrepancy after both normalizations excludes every such map. -/
theorem curvyObstruction {R R' : Arith} {Q : ℕ → EpochWire R G} {B : ℕ → EpochWire R' G}
    {p q : Pack} {f : Profile G}
    (hp : curvyPriced Q T) (he : T.Energized h E) (hc : Certificate T.slots.number h E)
    (bp : curvyPriced B U) (be : U.Energized k D) (bc : Certificate U.slots.number k D)
    (hr : 0 < (Q p.level).bundle.rank) (br : 0 < (B q.level).bundle.rank)
    (fit : f.mass < p.size) (room : f.mass < q.size)
    (hne : curvyExcess Q p f ≠ curvyExcess B q f) :
    ¬ ∃ e : S.NomEmb V, T.slots.map e.toHom = U.slots := by
  rintro ⟨e, hs⟩
  apply hne
  rw [curvyExcess_eq hp he hr fit, curvyExcess_eq bp be br room]
  exact curvyNominal he hc be bc e hs f

#print axioms curvyNominal
#print axioms curvyObstruction
end OAI.NumberTheory.Langlands.ArithmeticIntersections
