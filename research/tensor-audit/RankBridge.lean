module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRank.Rank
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

variable {R : Arith} [LengthComplete R.G] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]
variable {l : t.Label G} {m : PrimeMotion P G}

/-- Actual rank closure before and after the horizon condition. -/
theorem actual_probe_rank (v : l.PrePhase m) :
    l.Probe m ∧ (m.Horizon → l.Interpolates) :=
  HaveTapeRank.result v

theorem actual_kernel_rank (v : l.Phase m) {w : ℝ} (hw : 0 ≤ w)
    (f : Profile G) :
    rk (l.kernel w f) = t.mult * max (w - f.mass) 0 :=
  v.interpolates hw f

/-- Saturation is the precise boundary of the rank formula; rank is zero
at equality as well as above it. -/
theorem actual_rank_zero_iff (v : l.Phase m) {w : ℝ} (hw : 0 ≤ w)
    (f : Profile G) :
    rk (l.kernel w f) = 0 ↔ w ≤ f.mass := by
  rw [actual_kernel_rank v hw f, mul_eq_zero, or_iff_right v.tape.mult_pos.ne']
  constructor
  · intro h
    have := le_max_left (w - f.mass) (0 : ℝ)
    linarith
  · intro h
    exact max_eq_right (sub_nonpos.mpr h)

/-- Equal profile mass is enough for equal ranks, not equality of cuts,
degrees, height functions or energy. -/
theorem equal_mass_rank (v : l.Phase m) {w : ℝ} (hw : 0 ≤ w)
    {f g : Profile G} (h : f.mass = g.mass) :
    rk (l.kernel w f) = rk (l.kernel w g) := by
  rw [actual_kernel_rank v hw f, actual_kernel_rank v hw g, h]

/-- The exact difference of generic ranks beyond saturation depends only
on width change. This is not a price/energy comparison. -/
theorem rank_width_difference (v : l.Phase m) {u w : ℝ}
    (f : Profile G) (hu : f.mass ≤ u) (hw : f.mass ≤ w) :
    rk (l.kernel w f) - rk (l.kernel u f) = t.mult * (w - u) := by
  rw [actual_kernel_rank v (f.mass_nonneg.trans hw) f,
    actual_kernel_rank v (f.mass_nonneg.trans hu) f,
    max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr hw)]
  ring

/-- At an admissible common width the meet of profiles is the join of
their kernels. A rank comparison without the kernel laws would not imply
this structural equality. -/
theorem actual_kernel_meet (v : l.Phase m) {f g : Profile G} {w : ℝ}
    (fit : (f ⊔ g).mass ≤ w) :
    l.kernel w (f ⊓ g) = l.kernel w f ⊔ l.kernel w g :=
  v.interpolates.kernel_inf v.label v.tape fit

end CurvyAudit
