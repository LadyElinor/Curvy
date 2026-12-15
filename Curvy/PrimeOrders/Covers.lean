module

public import Curvy.Companions.ThreeSites
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Two finite fibres over the same additive parameter

The cover equations are those of §3 in the December 14 Beal manuscript.
All counts here are over ℂ. Denominators are checked before dividing.
-/

@[expose] public section
namespace Curvy.PrimeOrders.Covers
open ThreeSites Complex Polynomial Finset
noncomputable section

theorem root_count {n : ℕ} (hn : 0 < n) {b : ℂ} (hb : b ≠ 0) :
    (nthRootsFinset n b).card = n := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq b hn
  have hz0 : z ≠ 0 := fun he => hb (by rw [← hz, he, zero_pow hn.ne'])
  refine Eq.trans ?_ (Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset
  refine card_bij (fun u _ => u/z) ?_ ?_ ?_
  · intro u hu
    rw [mem_nthRootsFinset hn, div_pow, hz, (mem_nthRootsFinset hn b).mp hu, div_self hb]
  · exact fun _ _ _ _ he => (div_left_inj₀ hz0).mp he
  · intro u hu
    refine ⟨u*z, ?_, mul_div_cancel_right₀ _ hz0⟩
    rw [mem_nthRootsFinset hn, mul_pow, (mem_nthRootsFinset hn 1).mp hu, one_mul, hz]

def twist (α r : ℂ) := α * ((1+r)/(1-r))

def fibre (m : ℕ) (α b : ℂ) :=
  (nthRootsFinset m b).biUnion fun r => nthRootsFinset 3 (twist α r)

variable {m : ℕ} {α b r u : ℂ}

theorem excludes (hm : 0 < m) (he : (-1 : ℂ)^m = 1) (hb : b ≠ 1)
    (hr : r ∈ nthRootsFinset m b) : 1-r ≠ 0 ∧ 1+r ≠ 0 := by
  have hr' := (mem_nthRootsFinset hm b).mp hr
  constructor
  · intro h
    exact hb (by rw [← hr', ← sub_eq_zero.mp h, one_pow])
  · intro h
    exact hb (by rw [← hr', show r = -1 by linear_combination h, he])

theorem invert (ha : α ≠ 0) (hr : 1-r ≠ 0) (hu : u^3 = twist α r) :
    u^3+α ≠ 0 ∧ (u^3-α)/(u^3+α) = r := by
  have eq : u^3*(1-r) = α*(1+r) := by rw [hu,twist, mul_assoc,div_mul_cancel₀ _ hr]
  have ne : u^3+α ≠ 0 := by
    intro h
    apply ha
    linear_combination ((1-r)*h - eq)/2
  exact ⟨ne,(div_eq_iff ne).mpr (by linear_combination eq)⟩

theorem count (hm : 0 < m) (he : (-1 : ℂ)^m = 1) (ha : α ≠ 0)
    (hzero : b ≠ 0) (hb : b ≠ 1) :
    (fibre m α b).card = m*3 := by
  have dis : (↑(nthRootsFinset m b) : Set ℂ).PairwiseDisjoint
      (fun r => nthRootsFinset 3 (twist α r)) := by
    intro r hr s hs hne
    apply disjoint_left.mpr
    intro u hu hv
    have inv {t : ℂ} (ht : t ∈ nthRootsFinset m b)
        (hw : u ∈ nthRootsFinset 3 (twist α t)) :=
      (invert ha (excludes hm he hb ht).1 ((mem_nthRootsFinset (by decide) _).mp hw)).2
    exact hne ((inv hr hu).symm.trans (inv hs hv))
  rw [fibre, card_biUnion dis]
  refine (sum_const_nat (m := 3) ?_).trans (by rw [root_count hm hzero])
  intro r hr
  obtain ⟨h₁,h₂⟩ := excludes hm he hb hr
  exact root_count (by decide) (mul_ne_zero ha (div_ne_zero h₂ h₁))

/-- After clearing denominators this is a single equation in the mark u. -/
theorem mem_fibre (hm : 0 < m) (he : (-1 : ℂ)^m = 1) (ha : α ≠ 0) (hb : b ≠ 1) :
    u ∈ fibre m α b ↔ (u^3-α)^m = b * (u^3+α)^m := by
  rw [fibre,mem_biUnion]
  constructor
  · rintro ⟨r,hr,hu⟩
    obtain ⟨hn,hi⟩ := invert ha (excludes hm he hb hr).1
      ((mem_nthRootsFinset (by decide) _).mp hu)
    have e := (mem_nthRootsFinset hm b).mp hr
    rw [← hi,div_pow] at e
    exact (div_eq_iff (pow_ne_zero _ hn)).mp e
  · intro h
    have hn : u^3+α ≠ 0 := by
      intro e
      rw [e,zero_pow hm.ne',mul_zero] at h
      have e' := eq_zero_of_pow_eq_zero h
      apply ha
      linear_combination (e-e')/2
    let r := (u^3-α)/(u^3+α)
    have hr : r ∈ nthRootsFinset m b := by
      rw [mem_nthRootsFinset hm, show r = (u^3-α)/(u^3+α) from rfl, div_pow, div_eq_iff (pow_ne_zero _ hn)]
      exact h
    refine ⟨r,hr, (mem_nthRootsFinset (by decide) _).mpr ?_⟩
    rw [twist,← mul_div_assoc, eq_div_iff (excludes hm he hb hr).1]
    change u^3*(1-(u^3-α)/(u^3+α)) = α*(1+(u^3-α)/(u^3+α))
    field_simp
    ring

/-- The parameter uses the first two sites. Distance from 1 records their sum. -/
def base (t : Triple) : ℂ := -(t.a : ℂ) / t.b

theorem base_sum (t : Triple) : 1-base t = (t.c : ℂ)/t.b := by
  have hb : (t.b : ℂ) ≠ 0 := by exact_mod_cast t.hb.ne'
  rw [base, ← t.add, Nat.cast_add]
  field_simp
  ring

theorem regular (t : Triple) : base t ≠ 0 ∧ base t ≠ 1 := by
  have ha : (t.a : ℂ) ≠ 0 := by exact_mod_cast t.ha.ne'
  have hb : (t.b : ℂ) ≠ 0 := by exact_mod_cast t.hb.ne'
  have hc : (t.c : ℂ) ≠ 0 := by exact_mod_cast t.hc.ne'
  refine ⟨div_ne_zero (neg_ne_zero.mpr ha) hb, fun h => div_ne_zero hc hb ?_⟩
  rw [← base_sum, h, sub_self]

theorem six_twelve (t : Triple) :
    (fibre 2 1 (base t)).card = 6 ∧ (fibre 4 I (base t)).card = 12 :=
  ⟨count (by decide) (by norm_num) one_ne_zero (regular t).1 (regular t).2,
   count (by decide) (by norm_num) I_ne_zero (regular t).1 (regular t).2⟩

end
end Curvy.PrimeOrders.Covers
