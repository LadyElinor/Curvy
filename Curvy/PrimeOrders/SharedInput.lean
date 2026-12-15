module

public import Curvy.PrimeOrders.Orders
import Mathlib.Tactic.LinearCombination

/-! # Finite shared input over the existing residue cells

At frequencies u and pu take rows (1,u) and (1,pu) on the same
two-entry column. Identify the ideal of possible second readings
after the first vanishes. This is a finite model, with no assertion
that these rows give the period-ring measurements.
-/

@[expose] public section
namespace Curvy.PrimeOrders.SharedInput
open Geometry ReturnClasses.Support
noncomputable section

variable {p k u : ℕ}

def row (u : ℕ) (x y : Cell p k) := x + (u : Cell p k)*y

theorem isolated (u : ℕ) (z : Cell p k) : ∃ x y, row u x y = z :=
  ⟨z,0,by simp [row]⟩

theorem range_iff (u n : ℕ) (z : Cell p k) :
    (∃ x y, row u x y = 0 ∧ row (u+n) x y = z) ↔
    z ∈ Ideal.span {(n : Cell p k)} := by
  rw [Ideal.mem_span_singleton]
  simp only [row, Nat.cast_add]
  constructor
  · rintro ⟨x,y,h,rfl⟩
    exact ⟨y,by linear_combination h⟩
  · rintro ⟨y,rfl⟩
    exact ⟨-(u*y),y,by ring, by ring⟩

/-- The admissible differences are the multiples of u since p-1 is a unit. -/
theorem common (hp : p.Prime) (hu : u ≠ 0) (a b : Cell p k) :
    (∃ x y, row u x y = a ∧ row (p*u) x y = b) ↔
    Ideal.Quotient.mk (Ideal.span {(u : Cell p k)}) a =
      Ideal.Quotient.mk (Ideal.span {(u : Cell p k)}) b := by
  let n := (p-1)*u
  have hp' : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have hn : n ≠ 0 := mul_ne_zero hp'.ne' hu
  have hv : n.factorization p = u.factorization p := by
    have h : ¬ p ∣ p-1 := fun e => (Nat.sub_lt hp.pos zero_lt_one).not_ge
      (Nat.le_of_dvd hp' e)
    rw [show n = (p-1)*u by rfl,Nat.factorization_mul hp'.ne' hu,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd h,zero_add]
  have hid : Ideal.span {(n : Cell p k)} = Ideal.span {(u : Cell p k)} := by
    rw [kernel k hp hn,kernel k hp hu]
    exact congrArg (fun j => RingHom.ker (ReturnClasses.Resolution.lower p
      (min_le_left k j))) hv
  rw [eq_comm (a := Ideal.Quotient.mk _ a),Ideal.Quotient.eq,← hid, ← range_iff u,
    show u+n = p*u by rw [show n = (p-1)*u from rfl, Nat.sub_mul, one_mul,
      Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ hp.pos)]]
  constructor
  · rintro ⟨x,y,h₁,h₂⟩
    exact ⟨x-a,y, by unfold row at *; linear_combination h₁,
      by unfold row at *; linear_combination h₂⟩
  · rintro ⟨x,y,h₁,h₂⟩
    exact ⟨x+a,y, by unfold row at *; linear_combination h₁,
      by unfold row at *; linear_combination h₂⟩

/-- The same four-level experiment computes the selected product, using
only prime candidates and the number of distinguishable output classes. -/
theorem product (hu : u ≠ 0) :
    (∏ p ∈ (Finset.range (u+1)).filter
      (fun p => p.Prime ∧ 5 ≤ p ∧ Nat.log p (Nat.card (Q p 4 u)) = 3), p) = P u := by
  unfold P selected layer
  rw [← active_eq 4 hu (by decide)]
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  apply Finset.ext
  intro p
  unfold active
  rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
  unfold depth
  constructor
  · rintro ⟨h,hp,h5,hd⟩
    have h' : u.factorization p = 3 := (exact_order hp hu).mp hd
    have h₁ : 1 < Nat.card (Q p 4 u) := by
      rw [size 4 hp hu,h']
      exact one_lt_pow₀ hp.one_lt (by decide)
    exact ⟨⟨⟨h,hp,h₁⟩,hd⟩,h5⟩
  · rintro ⟨⟨⟨h,hp,_⟩,hd⟩,h5⟩
    exact ⟨h,hp,h5,hd⟩

end
end Curvy.PrimeOrders.SharedInput
