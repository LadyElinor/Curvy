import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochTheory.EpochAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Energization

/-! Recover a price from a wire and compare to a packet with arbitrary
earlier history. Only the displayed zero-epoch and energized laws are used. -/
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Langlands Packet
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {R : Arith} {S : Space}

def curvyPriced (Q : ℕ → EpochWire R G) (T : Stage G ℝ S) : Prop :=
  ∀ (p : Pack) (f : Profile G), (Q p.level).bundle.height ((Q p.level).slot f) =
    ENNReal.ofReal (Q p.level).bundle.rank * T.gauge 0 (T.slot p (.single 0 f))

def curvyCharge (Q : ℕ → EpochWire R G) (p : Pack) (f : Profile G) : ℝ≥0∞ :=
  ENNReal.ofReal p.size *
    ((Q p.level).bundle.height ((Q p.level).slot f) / ENNReal.ofReal (Q p.level).bundle.rank)

def curvyExcess (Q : ℕ → EpochWire R G) (p : Pack) (f : Profile G) : ℝ≥0∞ :=
  curvyCharge Q p f - ENNReal.ofReal ((p.size - f.mass) * f.moment)

variable {Q : ℕ → EpochWire R G} {T : Stage G ℝ S}
    {h : ℝ → Profile G → ℝ≥0∞} {E : (TimeGroup G → ℝ) → ℝ≥0∞}
    {p : Pack} {f : Profile G}

theorem curvyCharge_eq (hp : curvyPriced Q T) (he : T.Energized h E)
    (hr : 0 < (Q p.level).bundle.rank) (g : Profile G) :
    curvyCharge Q p g = h p.size g := by
  rw [curvyCharge, hp p g, ← he.slot_eq 0 p g]
  congr 1
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top).mp
  exact ENNReal.mul_div_cancel (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top

theorem curvyExcess_eq (hp : curvyPriced Q T) (he : T.Energized h E)
    (hr : 0 < (Q p.level).bundle.rank) (fit : f.mass < p.size) :
    curvyExcess Q p f = E f.signal := by
  rw [curvyExcess, curvyCharge_eq hp he hr, he.affine f p.size fit, energyHeight,
      ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]

/-- The packets need not have the same size. The gauge is multiplied by
the parent size, whereas the affine correction uses the remaining width. -/
theorem curvyHistory (hp : curvyPriced Q T) (he : T.Energized h E)
    (hr : 0 < (Q p.level).bundle.rank) (fit : f.mass < p.size)
    (q : Pack) (i : ℝ) (b : MP G ℝ) (early : ∀ j ∈ b.support, j < i)
    (room : f.mass < q.size - b.mass) :
    ENNReal.ofReal q.size * T.gauge i (T.slot q (b + Finsupp.single i f)) -
      ENNReal.ofReal ((q.size - b.mass - f.mass) * f.moment) = curvyExcess Q p f := by
  rw [he.cost_eq i q b early f, he.affine f _ room, energyHeight,
    ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top, curvyExcess_eq hp he hr fit]

#print axioms curvyCharge_eq
#print axioms curvyExcess_eq
#print axioms curvyHistory
end OAI.NumberTheory.Langlands.ArithmeticIntersections
