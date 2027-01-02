import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Static
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.SimultaneousTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Average
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.AggClose
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.TransferHub
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.TransferLane
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.TransferTight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.Base.HaveHome

/-! Two routes through the pinned arithmetic intersection construction. -/
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter Price
open scoped Ac _root_.Topology

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  (p : Passage U R S) {x : ∀ i, Hub (R i)} {F G : GField}

/-- For two tight slot families on the same uniformly integrable bundles,
equality at the canonical limit is equivalent to vanishing rank distance. -/
theorem curvySlotIff (u : UI U (fun i => (x i).X))
    (f : Profile F.G) (g : Profile G.G)
    (hf : Tight U (fun i => (x i).X) (fun i => (x i).slot F f))
    (hg : Tight U (fun i => (x i).X) (fun i => (x i).slot G g)) :
    (Hub.lim p x).slot F f = (Hub.lim p x).slot G g ↔
      Tendsto (fun i => dist ((x i).slot F f) ((x i).slot G g)) U.f (𝓝 0) := by
  have a := p.totalCut_spec _ u ((p.toTotal u).exists_Cut_of_tight hf)
  have b := p.totalCut_spec _ u ((p.toTotal u).exists_Cut_of_tight hg)
  have h := a.tendsto_dist b
  change Tendsto _ U.f (𝓝 (dist ((Hub.lim p x).slot F f) ((Hub.lim p x).slot G g))) at h
  constructor
  · intro he
    rwa [he, dist_self] at h
  · intro hz
    exact dist_eq_zero.mp (tendsto_nhds_unique h hz)

variable {A : ∀ i, Palettes (R i)} {K : I → Set GField} {r w : ℝ}

/-- Field compatibility at the limit with no exact finite compatibility
hypothesis. Each field separately obeys ranked slot and strip bounds. -/
theorem curvyApproxRefines
    (hF : ∀ᶠ i in U.f, IsSlots (x i).X r w ((x i).slot F) ∧
      Cheap F (x i).X r w ((x i).slot F))
    (hG : ∀ᶠ i in U.f, IsSlots (x i).X r w ((x i).slot G) ∧
      Cheap G (x i).X r w ((x i).slot G))
    (j : F ≤ G) :
    (∀ f, (Hub.lim p x).slot G (refineSlot j f) = (Hub.lim p x).slot F f) ↔
      ∀ f, Tendsto (fun i => dist ((x i).slot G (refineSlot j f)) ((x i).slot F f))
        U.f (𝓝 0) := by
  have u : UI U (fun i => (x i).X) :=
    .of_neutral ⟨r*w, hF.mono fun _ hi => hi.1.rank.le⟩ (hF.mono fun _ hi => hi.1.neutral)
  exact forall_congr' fun f =>
    curvySlotIff p u (refineSlot j f) f (tight_slot hG _) (tight_slot hF _)

/-- The two fields only need to be supported eventually, individually.
No target palette, place bridges or window comparison are requested. -/
theorem curvyPairRefines (h : ∀ᶠ i in U.f, (x i).Works (A i) (K i) r w)
    (hF : ∀ᶠ i in U.f, F ∈ K i) (hG : ∀ᶠ i in U.f, G ∈ K i)
    (j : F ≤ G) (f : Profile F.G) :
    (Hub.lim p x).slot G (refineSlot j f) = (Hub.lim p x).slot F f := by
  have slots {E : GField} (he : ∀ᶠ i in U.f, E ∈ K i) :
      ∀ᶠ i in U.f, IsSlots (x i).X r w ((x i).slot E) ∧
        Cheap E (x i).X r w ((x i).slot E) :=
    (h.and he).mono fun _ hi => ⟨(hi.1.active hi.2).toIsSlots, (hi.1.active hi.2).cheap⟩
  refine (curvyApproxRefines p (slots hF) (slots hG) j).mpr ?_ f
  intro g
  apply tendsto_const_nhds.congr'
  filter_upwards [h, hF, hG] with i hi hf hg
  exact (dist_eq_zero.mpr (hi.refine hf hg j g)).symm

/-- The complete working-hub transfer uses the actual closed upstream API. -/
theorem curvyHub {B : Palettes S} {L : Set GField}
    (e : Palettes.Reaches p A K B L)
    (h : ∀ᶠ i in U.f, (x i).Works (A i) (K i) r w) :
    (Hub.lim p x).Works B L r w :=
  (Finish.hubTransferAPI.transfer e).lim h

/-- A single field level with roots at positive integer widths suffices
to extract neutral objects of every positive real rank. -/
theorem curvyNeutrals {D : Arith} {C : Palettes D} {J : Set GField}
    (roots : ∀ n : ℕ, ∃ y : Hub D, y.Rooted C J 1 (n+1))
    (a : ℝ) (ha : 0 < a) : ∃ X : D.Bundle, X.Neutral ∧ X.rank = a := by
  obtain ⟨n,hn⟩ := exists_nat_gt a
  obtain ⟨y,hy⟩ := roots n
  have le : a ≤ (n : ℝ) + 1 := hn.le.trans (le_add_of_nonneg_right zero_le_one)
  let i : Ix := Finsupp.single (default : Nat.Primes) ((n : ℝ) + 1 - a)
  have hop : Hop ((n : ℝ) + 1) a i :=
    ⟨Finsupp.single_nonneg.mpr (sub_nonneg.mpr le), ha.le, by
      unfold i
      rw [Finsupp.degree_single, sub_sub_cancel]⟩
  have hh := hy.child hop
  exact ⟨(y.child i).X, hh.neutral, hh.rank.trans (one_mul _)⟩

/-- Static assembly with all five interfaces instantiated and no separate
neutral-object input. Base assumptions and rooted hubs remain explicit. -/
theorem curvyStatic {B : Base} [B.Valid] [B.Regular] [Full B.R] (T : PlaceTower)
    (root : ∀ k (n : ℕ), ∃ y : Hub B.R, y.Rooted B.pal (.Iic (T.K k)) 1 (n+1)) :
    ∃ s : Spindle B.R, s.Valid B.pal Set.univ 1 := by
  let := HaveCanSpec.proved
  let := Finish.avgHubAPI
  let := aggAPI
  let := Finish.hubTransferAPI
  let := Base.haveHome
  exact staticAssembly T (curvyNeutrals (root 0)) root

#print axioms curvySlotIff
#print axioms curvyApproxRefines
#print axioms curvyPairRefines
#print axioms curvyHub
#print axioms curvyNeutrals
#print axioms curvyStatic

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
