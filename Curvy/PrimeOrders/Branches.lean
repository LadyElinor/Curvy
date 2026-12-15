module

public import Curvy.PrimeOrders.Contacts
import Mathlib.Tactic.LinearCombination

/-! # The four branches of X above the unit

The fourth roots can be labelled by a single root near 1. The Möbius
map then gives two nonunit branches and two unit branches with opposite
signs. The norms of the displacements are exact on all four branches.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX
open Polynomial Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {i r s b : PadicAlgCl p}

def twist (i r : PadicAlgCl p) := i * ((1+r)/(1-r))
def points (i r : PadicAlgCl p) := nthRootsFinset 3 (twist i r)
def fibre (i b : PadicAlgCl p) :=
  (nthRootsFinset 4 b).biUnion (points i)

theorem unit_i (hi : i^2 = -1) : ‖i‖ = 1 := by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [← norm_pow,hi,norm_neg,norm_one]

theorem signs (hi : i^2 = -1) : i ≠ 1 ∧ i ≠ -1 := by
  constructor <;> rintro rfl <;> norm_num at hi

theorem i_ne_zero (hi : i^2 = -1) : i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [unit_i hi]; norm_num)

private theorem pair_units (hp : 5 ≤ p) (hi : i^2 = -1) :
    ‖1-i‖ = 1 ∧ ‖1+i‖ = 1 := by
  have hm : ‖1-i‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (PadicAlgCl.isNonarchimedean p _ _).trans ?_
    rw [norm_one,norm_neg,unit_i hi,max_self]
  have hp' : ‖1+i‖ ≤ 1 := by
    refine (PadicAlgCl.isNonarchimedean p _ _).trans ?_
    rw [norm_one,unit_i hi,max_self]
  have h : ‖1-i‖ * ‖1+i‖ = 1 := by
    rw [← norm_mul,show (1-i)*(1+i) = 2 by linear_combination -hi,unit_two hp]
  exact ⟨hm.antisymm (h.ge.trans (mul_le_of_le_one_right (norm_nonneg _) hp')),
    hp'.antisymm (h.ge.trans (mul_le_of_le_one_left (norm_nonneg _) hm))⟩

theorem inner_units (hp : 5 ≤ p) (hi : i^2 = -1) (hr : ‖r-1‖ < 1) :
    ‖1-i*r‖ = 1 ∧ ‖1+i*r‖ = 1 := by
  obtain ⟨a,b⟩ := pair_units hp hi
  constructor
  · apply perturb a
    rw [show 1-i*r-(1-i) = -(i*(r-1)) by ring,norm_neg,norm_mul,unit_i hi,one_mul]
    exact hr
  · apply perturb b
    rw [show 1+i*r-(1+i) = i*(r-1) by ring,norm_mul,unit_i hi,one_mul]
    exact hr

theorem inner (hp : 5 ≤ p) (hi : i^2 = -1) (hr : ‖r-1‖ < 1) :
    ‖twist i (i*r)+1‖ = ‖r-1‖ ∧ ‖twist i (-(i*r))-1‖ = ‖r-1‖ := by
  obtain ⟨a,b⟩ := inner_units hp hi hr
  obtain ⟨c,d⟩ := pair_units hp hi
  have ha := norm_ne_zero_iff.mp (a.trans_ne one_ne_zero)
  have hb := norm_ne_zero_iff.mp (b.trans_ne one_ne_zero)
  constructor
  · rw [show twist i (i*r)+1 = (1+i)*(1-r)/(1-i*r) by
          rw [twist,← mul_div_assoc,div_add_one ha]
          congr 1
          linear_combination r*hi,
        norm_div,norm_mul,a,d,one_mul,div_one,norm_sub_rev]
  · rw [show twist i (-(i*r))-1 = (1-i)*(r-1)/(1+i*r) by
          rw [twist,sub_neg_eq_add,← mul_div_assoc,div_sub_one hb]
          congr 1
          linear_combination -r*hi,
        norm_div,norm_mul,b,c,one_mul,div_one]

theorem outer (hp : 5 ≤ p) (hi : i^2 = -1) (hr : ‖r-1‖ < 1) :
    ‖twist i r‖ = ‖r-1‖⁻¹ ∧ ‖twist i (-r)‖ = ‖r-1‖ := by
  have h : ‖1+r‖ = 1 := perturb (unit_two hp) (by rwa [show 1+r-2 = r-1 by ring])
  simp only [twist,norm_mul,norm_div,unit_i hi,one_mul,sub_neg_eq_add,← sub_eq_add_neg,h,
    norm_sub_rev (1:PadicAlgCl p) r,one_div,div_one, and_self]

theorem regular (hb : b ≠ 1) (hr : r ∈ nthRootsFinset 4 b) :
    1-r ≠ 0 ∧ 1+r ≠ 0 := by
  have h := (mem_nthRootsFinset (by decide) _).mp hr
  constructor
  · intro he
    apply hb
    rw [← h,← sub_eq_zero.mp he,one_pow]
  · intro he
    apply hb
    rw [← h,show r = -1 by linear_combination he]
    norm_num

theorem disjoint (hi : i^2 = -1) (hb : b ≠ 1) :
    (↑(nthRootsFinset 4 b) : Set (PadicAlgCl p)).PairwiseDisjoint (points i) := by
  intro r hr s hs hne
  apply disjoint_left.mpr
  intro u hur hus
  have h := ((mem_nthRootsFinset (by decide : 0 < 3) _).mp hur).symm.trans
    ((mem_nthRootsFinset (by decide : 0 < 3) _).mp hus)
  unfold twist at h
  have e := (div_eq_div_iff (regular hb hr).1 (regular hb hs).1).mp
    (mul_left_cancel₀ (i_ne_zero hi) h)
  apply hne
  linear_combination e/2

theorem three_points (hi : i^2 = -1) (hb : b ≠ 1)
    (hr : r ∈ nthRootsFinset 4 b) : (points i r).card = 3 :=
  count (by decide) (mul_ne_zero (i_ne_zero hi)
    (div_ne_zero (regular hb hr).2 (regular hb hr).1))

theorem twelve (hi : i^2 = -1) (h₀ : b ≠ 0) (hb : b ≠ 1) : (fibre i b).card = 12 := by
  rw [fibre,card_biUnion (disjoint hi hb)]
  exact (sum_const_nat (m:=3) (fun _ hr => three_points hi hb hr)).trans
    (by rw [count (by decide) h₀])

theorem four_branches (hi : i^2 = -1) (hr : r^4 = b) :
    nthRootsFinset 4 b = {r,-r,i*r,-(i*r)} := by
  ext t
  have e : t^4-b = (t-r)*(t+r)*(t-i*r)*(t+i*r) := by
    rw [← hr]
    linear_combination (t^2-r^2)*r^2*hi
  rw [mem_nthRootsFinset (by decide),← sub_eq_zero,e]
  simp only [mul_eq_zero,sub_eq_zero,← eq_neg_iff_add_eq_zero,mem_insert,mem_singleton]
  tauto

theorem sum_four (hi : i^2 = -1) (hr : r^4 = b) (hr₀ : r ≠ 0)
    (f : PadicAlgCl p → ℝ) :
    ∑ t ∈ nthRootsFinset 4 b, f t = f r + (f (-r) + (f (i*r) + f (-(i*r)))) := by
  have a : r ≠ -r := fun h => hr₀ (by linear_combination h/2)
  have d : i*r ≠ -(i*r) := fun h =>
    mul_ne_zero (i_ne_zero hi) hr₀ (by linear_combination h/2)
  have u : r ≠ i*r := fun h => (signs hi).1 (mul_right_cancel₀ hr₀ (by rwa [one_mul,eq_comm]))
  have v : -r ≠ i*r := fun h => (signs hi).2 (mul_right_cancel₀ hr₀ (by rwa [neg_one_mul,eq_comm]))
  have u' : -r ≠ -(i*r) := fun h => u (neg_injective h)
  have v' : r ≠ -(i*r) := fun h => v (neg_eq_iff_eq_neg.mpr h)
  rw [four_branches hi hr,sum_insert (by simp [a,u,v']),sum_insert (by simp [v,u']),
    sum_insert (by simp [d]),sum_singleton]

end Curvy.PrimeOrders.LocalX
end
