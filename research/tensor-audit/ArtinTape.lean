import OAI.NumberTheory.Langlands.FundamentalCurve.ArtinProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.DualNarrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualSpindle.Good.DualClosing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.EmitterArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Turns
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ClosureLocal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ArtinPhase
import OAI.NumberTheory.Langlands.Base.Dual.DualArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

variable {B : Base} {d : DualSpindle B}

/-- Extract just the three emitter conditions used for a given field.
No horizon or level hypothesis occurs in this step. -/
theorem curvyArtinTape (hd : d.Good) (F : GField)
    (ht : d.etape.Valid) (hv : (d.color F).Valid)
    (hc : (d.color F).Clustered (d.E.pal F)) :
    (d.label F).Artin F := by
  let := hd.primal
  let := hd.emitter
  let := Arith.haveGroupingKit
  let := Arith.HaveCanSpec.proved
  let := ETape.ReversalAPI.proved
  have turns : d.etape.Turns d.r B.P :=
    ETape.ReversalAPI.turns ht B.valid_P hd.dual.prime
  refine ⟨turns.valid, turns.full, rfl, turns.label hv, turns.priced hv, ?_⟩
  intro p hp
  have hl : (d.color F).LocalAt p ((d.E.artin F).h p) := emitter_artin hc hp
  exact ETape.ReversalLocalAPI.local_turns hv ht B.valid_P hd.dual.prime hl
    (fun _ _ hm => hd.dual.artin_matches hm F)

/-- One fixed spindle supplies all labels on one tape at each bandwidth.
The phase and degree comparison use the very same restricted label. -/
theorem curvyArtinFamily [HaveHorizonFrob] (hd : d.Good)
    (hc : d.s.Closes d.E.pal Set.univ 1)
    {L : ℝ} (h : L ≤ 0.54) (hL : 0 < L) :
    (d.tape.narrow h).Full ∧
    ∀ F : GField, ((d.label F).narrow h).Phase (B.artin F) ∧
      ∀ H w f, ((d.label F).narrow h).qdeg H w f = (d.label F).qdeg (H.relax h) w f := by
  let := hd.primal
  let := Arith.haveGroupingKit
  let := Tape.Label.artinAPI_of
  have ha (F : GField) := curvyArtinTape hd F hc.valid (hc.color trivial) (hc.clustered trivial)
  refine ⟨(ha ⊥).full.narrow h, fun F => ⟨((ha F).back h hL).phase, ?_⟩⟩
  exact (d.label F).narrow_qdeg h

theorem curvyArtinLevels [HaveHorizonFrob] (hd : d.Good)
    (hc : d.s.Closes d.E.pal Set.univ 1) (F : GField) : (B.artin F).IsLevel := by
  have h := curvyArtinFamily hd hc (L := 1/50) (by norm_num) (by norm_num)
  exact (h.2 F).1.isLevel h.1

/-- Reversal takes annihilators of complementary cells. Pullback along
field restriction commutes with complement, including after narrowing. -/
theorem curvyArtinCells (hc : d.s.Closes d.E.pal Set.univ 1)
    {F K : GField} (i : F ≤ K) {L : ℝ} (h : L ≤ 0.54)
    (H : Box L) (w : ℝ) (s : Set F.G) :
    ((d.label K).narrow h).cell H w (GField.res i ⁻¹' s) =
      ((d.label F).narrow h).cell H w s := by
  have href : (d.color K).Refines (d.color F) i := hc.refines i trivial trivial
  exact congrArg (fun X => d.r.cut X) (href (H.relax h) w sᶜ)

/-- The smaller label recognizes the restricted larger Frobenius
function at a prime retained by the smaller field. -/
theorem curvyArtinLocal (hd : d.Good) (hc : d.s.Closes d.E.pal Set.univ 1)
    {F K : GField} (i : F ≤ K) {L : ℝ} (h : L ≤ 0.54)
    {p : Nat.Primes} (hp : p ∈ (B.artin F).retained) :
    ((d.label F).narrow h).LocalAt p (fun e => GField.res i ((B.artin K).h p e)) := by
  let := hd.primal
  let := Arith.haveGroupingKit
  have ha := curvyArtinTape hd F hc.valid (hc.color trivial) (hc.clustered trivial)
  rw [show (fun e => GField.res i ((B.artin K).h p e)) = (B.artin F).h p from
    funext (B.res_artin i hp)]
  exact (ha.localAt hp).narrow h

#print axioms curvyArtinTape
#print axioms curvyArtinFamily
#print axioms curvyArtinLevels
#print axioms curvyArtinCells
#print axioms curvyArtinLocal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
