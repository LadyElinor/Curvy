module

public import Curvy.BranchPeriodicity
import Mathlib.Algebra.BigOperators.Intervals

/-! # Descent by the odd return on the observed label

At a character with 3-primary kernel of order 3^h, cubing advances h by one.
On the quadratic root sheets it multiplies the phase by an odd unit, hence
preserves the shell. This module computes the resulting difference complex
on the selected coefficient space. It imposes invariance as an additional
condition, separate from reversibility of the dyadic return.
-/

@[expose] public section

namespace Curvy.BranchSupport

open ReversibleQuotient

/-- Pullback along the transition from label h to label h+1. -/
def advance : Module.End ℚ (Sections ℕ) where
  toFun x := (fun h => x.1 (h+1), ⟨fun h => x.2.val (h+1), fun h => x.2.property (h+1)⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem advance_commutes (x : Sections ℕ) :
    advance (forward ℕ x) = forward ℕ (advance x) ∧
    advance (reverse ℕ x) = reverse ℕ (advance x) := ⟨rfl, rfl⟩

theorem advance_preserves_transient :
    transient (forward ℕ) ≤ (transient (forward ℕ)).comap advance := by
  intro x hx
  obtain ⟨ha, N, hN⟩ := (transient_iff _).1 hx
  exact (transient_iff (advance x)).2
    ⟨funext (fun h => congrFun ha (h+1)), N, fun h => hN (h+1)⟩

def oddReturn : Module.End ℚ (Stable ℕ) :=
  (transient (forward ℕ)).mapQ _ advance advance_preserves_transient

theorem oddReturn_mk (x : Sections ℕ) :
    oddReturn ((transient (forward ℕ)).mkQ x) =
      (transient (forward ℕ)).mkQ (advance x) := rfl

theorem oddReturn_commutes (x : Stable ℕ) :
    oddReturn (action ℕ x) = action ℕ (oddReturn x) ∧
    oddReturn ((action ℕ).symm x) = (action ℕ).symm (oddReturn x) := by
  obtain ⟨x, rfl⟩ := (transient (forward ℕ)).mkQ_surjective x
  exact ⟨rfl, rfl⟩

/-- A single central scalar on all labels. -/
def common : ℚ →ₗ[ℚ] Stable ℕ where
  toFun c := central (fun _ => c)
  map_add' a b := by
    unfold central
    rw [← map_add]
    congr 1
    exact Prod.ext rfl (add_zero _).symm
  map_smul' c a := by
    change central (fun _ => c • a) = c • central (fun _ => a)
    unfold central
    rw [← map_smul]
    congr 1
    exact Prod.ext rfl (smul_zero c).symm

theorem common_injective : Function.Injective common := by
  intro a b he
  exact congrFun (congrArg (restriction ℕ) he) 0

/-- Equality after passage to the quotient gives a single bound on the
differences between adjacent rows. Above that bound all rows equal row zero. -/
theorem odd_invariant_iff (x : Stable ℕ) :
    oddReturn x = x ↔ ∃ c : ℚ, common c = x := by
  constructor
  · obtain ⟨a, rfl⟩ := (transient (forward ℕ)).mkQ_surjective x
    intro he
    obtain ⟨hc, N, hN⟩ := (transient_iff _).1
      ((Submodule.Quotient.eq (transient (forward ℕ)) (x := advance a) (y := a)).mp he)
    obtain ⟨K, hK⟩ := a.2.property 0
    have values (h : ℕ) : a.1 h = a.1 0 := by
      induction h with
      | zero => rfl
      | succ h ih =>
        exact (sub_eq_zero.mp (show a.1 (h+1) - a.1 h = 0 from congrFun hc h)).trans ih
    have tails (j : ℕ) (hj : max N K ≤ j) (h : ℕ) : a.2.val h j = 0 := by
      induction h with
      | zero => exact hK j ((le_max_right _ _).trans hj)
      | succ h ih =>
        exact (sub_eq_zero.mp (show a.2.val (h+1) j - a.2.val h j = 0 from
          hN h j ((le_max_left _ _).trans hj))).trans ih
    refine ⟨a.1 0, Eq.symm ?_⟩
    apply (Submodule.Quotient.eq (transient (forward ℕ)) (x := a) (y := (fun _ => a.1 0, 0))).mpr
    apply (transient_iff _).2
    refine ⟨sub_eq_zero.mpr (funext values), max N K, ?_⟩
    intro h j hj
    exact sub_eq_zero.mpr (tails j hj h)
  · rintro ⟨c, rfl⟩
    rfl

/-- Prefix summation in the label, using only finitely many rows at a time. -/
def primitive (x : Sections ℕ) : Sections ℕ :=
  (fun h => ∑ k ∈ Finset.range h, x.1 k,
    ⟨fun h j => ∑ k ∈ Finset.range h, x.2.val k j, by
      choose n hn using x.2.property
      intro h
      refine ⟨(Finset.range h).sup n, fun j hj => Finset.sum_eq_zero ?_⟩
      exact fun k hk => hn k j ((Finset.le_sup (f := n) hk).trans hj)⟩)

theorem advance_primitive (x : Sections ℕ) : advance (primitive x) - primitive x = x := by
  apply Prod.ext
  · funext h
    change (∑ k ∈ Finset.range (h+1), x.1 k) - (∑ k ∈ Finset.range h, x.1 k) = x.1 h
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  · apply Subtype.ext
    funext h j
    change (∑ k ∈ Finset.range (h+1), x.2.val k j) -
      (∑ k ∈ Finset.range h, x.2.val k j) = x.2.val h j
    rw [Finset.sum_range_succ, add_sub_cancel_left]

/-- No degree-one cokernel in the two-term complex of unrestricted rows. -/
theorem odd_difference_surjective : Function.Surjective (oddReturn - 1 : Module.End ℚ (Stable ℕ)) := by
  intro x
  obtain ⟨a, rfl⟩ := (transient (forward ℕ)).mkQ_surjective x
  refine ⟨(transient (forward ℕ)).mkQ (primitive a), ?_⟩
  change (transient (forward ℕ)).mkQ (advance (primitive a)) -
    (transient (forward ℕ)).mkQ (primitive a) = _
  rw [← map_sub, advance_primitive]

/-- The degree-zero kernel is canonically a single copy of ℚ. -/
abbrev CommonLine := LinearMap.ker (oddReturn - 1 : Module.End ℚ (Stable ℕ))

theorem mem_commonLine (x : Stable ℕ) : x ∈ CommonLine ↔ oddReturn x = x :=
  sub_eq_zero

noncomputable def commonEquiv : ℚ ≃ₗ[ℚ] CommonLine :=
  LinearEquiv.ofBijective
    (common.codRestrict CommonLine (fun c => (mem_commonLine _).2 rfl))
    ⟨fun _ _ h => common_injective (congrArg Subtype.val h), by
      intro x
      obtain ⟨c, hc⟩ := (odd_invariant_iff _).mp ((mem_commonLine _).mp x.property)
      exact ⟨c, Subtype.ext hc⟩⟩

theorem common_fixed (x : CommonLine) :
    action ℕ x.val = x.val ∧ (action ℕ).symm x.val = x.val := by
  obtain ⟨c, hc⟩ := (odd_invariant_iff _).mp ((mem_commonLine _).mp x.property)
  rw [← hc]
  have h : action ℕ (common c) = common c := rfl
  exact ⟨h, (action ℕ).symm_apply_eq.mpr h.symm⟩

end Curvy.BranchSupport
