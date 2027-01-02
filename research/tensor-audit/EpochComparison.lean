import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Assemble
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Source.SourceIndisc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Source

/-! Compare two placements directly in the source spaces. No identification
of the target predicate sorts or of their gauges is assumed. -/
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch
open Packet Filter
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {S V S' V' : Space} {κ : Type} {a : Mat}

def curvyPlace (A : Source G S) (e : κ → ℝ) (u : Place) :
    ∀ {i}, SlotVar G κ i → S.pred i
  | _, .slot p f => A.slot p (merge (clock u ∘ e) f)

def curvySample (A : Source G S) (e : κ → ℝ) (t : PPTerm (SlotVar G κ) a)
    (u : Place) : ℝ := S.len (t.eval (curvyPlace A e u))

def curvyLength (T : Stage G ℝ V) (e : κ → ℝ) (t : PPTerm (SlotVar G κ) a) : ℝ :=
  V.len (t.eval (slotEval V.toRawPP T.slot e))

variable {A : Source G S} {B : Source G S'}
    {U : Space.UL orderFrame (fun _ => S) V}
    {W : Space.UL orderFrame (fun _ => S') V'}
    {T : Stage G ℝ V} {R : Stage G ℝ V'}

/-- Compute the mixed length by taking the placement limit before
passing to the target. Compare Epoch.Source.SourceIndisc. -/
theorem curvyLengthLimit (hs : T.slot = A.slots U)
    (e : κ → ℝ) (t : PPTerm (SlotVar G κ) a) :
    Tendsto (curvySample A e t) orderFrame.f (𝓝 (curvyLength T e t)) := by
  have commute : U.cls (fun u => t.eval (curvyPlace A e u)) =
      t.eval (slotEval V.toRawPP T.slot e) := by
    induction t <;>
      simp only [PPTerm.eval, U.cls_top, U.cls_bot, U.cls_sup, U.cls_inf, U.cls_map, U.cls_pre, *]
    rename_i x
    cases x
    simp only [curvyPlace, slotEval, Source.slots, merge_mapDomain]
  unfold curvyLength
  rw [← commute]
  exact U.tendsto_len _

/-- A criterion for two realizations to have the same value on a
specified term. The source spaces, target spaces and time labels can differ. -/
theorem curvyCompare (hs : T.slot = A.slots U) (hr : R.slot = B.slots W)
    (e e' : κ → ℝ) (t : PPTerm (SlotVar G κ) a) :
    curvyLength T e t = curvyLength R e' t ↔
    Tendsto (fun u => curvySample A e t u - curvySample B e' t u)
      orderFrame.f (𝓝 0) := by
  have d := (curvyLengthLimit hs e t).sub (curvyLengthLimit hr e' t)
  constructor
  · intro h
    rwa [h, sub_self] at d
  · exact fun hd => sub_eq_zero.mp (tendsto_nhds_unique d hd)

/-- Changing the ultraproduct realization over the fixed frame
cannot change a mixed length. -/
theorem curvyRealization {W' : Space.UL orderFrame (fun _ => S) V'}
    (hs : T.slot = A.slots U) (hr : R.slot = A.slots W')
    (e : κ → ℝ) (t : PPTerm (SlotVar G κ) a) :
    curvyLength T e t = curvyLength R e t := by
  apply (curvyCompare hs hr e e t).mpr
  simp only [sub_self]
  exact tendsto_const_nhds

/-- Even with different time embeddings the source discrepancy tends
to zero along the common placement filter, for this fixed term. -/
theorem curvyReindex [T2Space G] [SecondCountableTopology G]
    [LinearOrder κ] [Finite κ] (hs : T.slot = A.slots U) (hg : T.gauge = A.gauges U)
    {e e' : κ → ℝ} (he : StrictMono e) (he' : StrictMono e')
    (t : PPTerm (SlotVar G κ) a) :
    Tendsto (fun u => curvySample A e t u - curvySample A e' t u)
      orderFrame.f (𝓝 0) :=
  (curvyCompare hs hs e e' t).mp (A.indisc U T hs hg e e' he he' t)

#print axioms curvyLengthLimit
#print axioms curvyCompare
#print axioms curvyRealization
#print axioms curvyReindex
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch
