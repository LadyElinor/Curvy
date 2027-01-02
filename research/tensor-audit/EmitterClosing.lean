import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ColorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ColorTheory.ClosesProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic

/-! Tests for field refinement in the upstream emitter. -/
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Price Spindle

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
variable {F K : GField}

/-- One evaluation above mass detects equality of two invariant cuts at every
width. The upward direction uses injectivity of radix pushforward. -/
theorem curvyOneWidth (ht : t.Laws) {B : Box L} {v : ℝ} (hv : B.mass < v)
    {x y : t.CutFam B} (hx : x.Invariant) (hy : y.Invariant)
    (he : (t.evG B v).push (x v) = (t.evG B v).push (y v)) :
    ∀ w, x w = y w := by
  have e : x v = y v := (ht.evG_monic hv).push_injective he
  intro w
  rcases le_total w v with h | h
  · rw [← hx default h, ← hy default h, e]
  · apply (ht.radSG_iso default B h).monic.push_injective
    rw [hx default h, hy default h, e]

/-- The witness width can depend on both box and subset. Exact invariance
is an explicit hypothesis stronger than the inclusion in Color.Valid.rad. -/
theorem curvyRefinesIff (ht : t.Laws) (c : t.Color F) (d : t.Color K) (i : F ≤ K)
    (hc : ∀ B Z, ETape.CutFam.Invariant (t := t) (B := B) (fun w => c.cell B w Z))
    (hd : ∀ B Z, ETape.CutFam.Invariant (t := t) (B := B) (fun w => d.cell B w Z)) :
    d.Refines c i ↔ ∀ (B : Box L) (Z : Set F.G), ∃ v, B.mass < v ∧
      (t.evG B v).push (d.cell B v (GField.res i ⁻¹' Z)) =
      (t.evG B v).push (c.cell B v Z) := by
  constructor
  · intro h B Z
    obtain ⟨v,hv⟩ := exists_gt B.mass
    exact ⟨v,hv,by rw [h B v Z]⟩
  · intro h B w Z
    obtain ⟨v,hv,e⟩ := h B Z
    exact curvyOneWidth ht hv (hd B (GField.res i ⁻¹' Z)) (hc B Z) e w

variable {s : Spindle R} {A : Palettes R} {S : Set GField} {r : ℝ}

/-- Independent route through a single width per box. No use of the
packaged refinement result or a ColorTheory instance. -/
theorem curvyRefinesFromNode (h : s.Seated A S r) (hf : F ∈ S) (hk : K ∈ S)
    (i : F ≤ K) : (s.color A.P r K).Refines (s.color A.P r F) i := by
  apply (curvyRefinesIff h.tape.toLaws _ _ i (fun B Z => h.invariant hf Z B)
    (fun B Z => h.invariant hk Z B)).mpr
  intro B Z
  obtain ⟨v,hv⟩ := exists_gt B.mass
  have v0 := B.mass_pos.le.trans hv.le
  refine ⟨v,hv,?_⟩
  rw [h.cell_ev hk _ v0, h.cell_ev hf _ v0, ← Seated.bar_refine]
  exact (h.valid.holds v0).refine hf hk i _

/-- Invoke the upstream constructor with all seven interfaces and the
grouping data exposed, rather than assuming the conclusion of assembly. -/
theorem curvyClosing [PricingTheory] [ArchPriceTheory] [ApertureTheory]
    [ScalarOffset] [ETape.StructureAPI] [BotPlaces] [Seated.ProjKit]
    (kits : ∀ T : Arith, GroupingKit T) [R.Ambient]
    (hs : s.Valid A S r) (hg : A.Good S) : s.Closes A S r :=
  (ColorTheory.of_price kits).close hs hg

/-- The actual upstream ColorClosure instance supplies the structural kits.
Pricing, archimedean pricing and aperture are still inputs. -/
theorem curvyEmitter [PricingTheory] [ArchPriceTheory] [ApertureTheory] [R.Ambient]
    (hs : s.Valid A S r) (hg : A.Good S) : s.Closes A S r :=
  hs.closes hg

#print axioms curvyOneWidth
#print axioms curvyRefinesIff
#print axioms curvyRefinesFromNode
#print axioms curvyClosing
#print axioms curvyEmitter
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
