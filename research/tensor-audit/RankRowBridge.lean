module
public import RankBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRow.Row
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
public import HeightAnchorBridge

/-! Exact consequences of the upstream rank and row closures. All geometric
phase/validity premises stay visible; neither local-factor data nor a
finite trace supplies them. -/

public noncomputable section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.ArithmeticIntersections
open OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
open Filter Set MeasureTheory
open scoped Ac ENNReal

namespace CurvyAudit

local instance : HaveTapeRank := HaveTapeRank.proved
local instance : HaveTapeRow := HaveTapeRow.proved

section Grade
variable {R : Arith} [LengthComplete R.G] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
theorem actual_grade (ht : t.Valid) {p : Nat.Primes} (hp : p ∈ t.uses) :
    t.GradeCross p :=
  ht.grade_cross hp

end Grade

section RankRow
variable {R : Arith} [LengthComplete R.G] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]
variable {l : t.Label G} {m : PrimeMotion P G}

/-- Actual row closure, including the independent grade condition. -/
theorem actual_row {p : Nat.Primes} {h : P.Eval p → G}
    (v : l.ValidAt p h) : l.Row p h :=
  v.row

/-- Use the actual row proof to obtain a single common eventual width
for all primes in a given finite retained set, with prime-dependent
depths. The width is not uniform over all primes. -/
theorem finite_row_width (v : l.Phase m) (F : Finset Nat.Primes)
    (sub : ↑F ⊆ m.retained) (cap : Profile G) :
    ∀ᶠ w in atTop, ∀ p ∈ F, ∃ d > 0, ∀ e : P.Eval p,
      ∀ a b : ℝ, a ≤ b → d ≤ b - a →
      ∀ f g : Profile G, f ≤ cap → g ≤ cap →
        l.HasContact p e (m.h p e) w a b f g := by
  refine (eventually_all_finite F.finite_toSet).mpr fun p hp => ?_
  have atp : l.ValidAt p (m.h p) :=
    ⟨v.tape,v.label,v.subset (sub hp),v.localAt (sub hp)⟩
  obtain ⟨d,dp,ev⟩ := (actual_row atp).broad cap
  filter_upwards [ev] with w hw
  exact ⟨d,dp,fun e a b ab long f g hf hg => hw e a b ab f g hf hg (.inl long)⟩

end RankRow

section Height
variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]
variable {l : t.Label G} {m : PrimeMotion P G}

/-- The actual rank, row and excess implementations now discharge the
corresponding interfaces in the previous height checkpoint. -/
theorem phase_height_closed_rank_row (v : l.Phase m)
    {E : (TimeGroup G → ℝ) → ℝ≥0∞} (law : HasHeightLaw l.source.height E) :
    HasHeightLaw l.source.height l.energy ∧
      IsSpectralEnergy l.energy m.retainedᶜ m.law ∧
      ∀ f : Profile G, l.energy f.signal ≠ ∞ ↔ l.Regular f :=
  phase_from_height v law

/-- Rank/row/excess also close the height anchor theorem; the remaining
stage, source, recovery, energization and price inputs are explicit. -/
theorem phase_anchor_closed_rank_row [HaveTapeSource] [KernelAPI] [RecoveryTheory.{0}]
    [Energization] (v : l.Phase m) {S : Space} (T : Stage G ℝ S) (ind : T.Indisc)
    (p : Pack) (price : ∀ (f : Profile G),
      l.source.height p.size f = ENNReal.ofReal p.size *
        T.gauge 0 (T.slot p (Finsupp.single 0 f))) :
    HasHeightLaw l.source.height l.energy ∧
      IsSpectralEnergy l.energy m.retainedᶜ m.law ∧
      ∀ f : Profile G, l.energy f.signal ≠ ∞ ↔ l.Regular f :=
  phase_from_stage_anchor v T ind p price

end Height
end CurvyAudit
