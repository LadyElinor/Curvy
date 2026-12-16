module

public import Curvy.SymbolPhases
import Mathlib.Tactic.Ring

/-! # The symbol in the dyadic quotients of rational Milnor K₂

A torsion class can in principle be divisible. Reduction of its tame
symbol at five rules that out here. Projection in this system and
simultaneously doubling two phase digits are different operations.
-/

@[expose] public section
namespace Curvy.Steinberg
noncomputable section

def multiples (n : ℕ) : AddSubgroup K₂ := (nsmulAddMonoidHom (2^n)).range

abbrev Level (n : ℕ) := K₂ ⧸ multiples n

def atLevel (n : ℕ) : K₂ →+ Level n := QuotientAddGroup.mk' (multiples n)

theorem level_zero_iff (n : ℕ) (x : K₂) :
    atLevel n x = 0 ↔ ∃ y : K₂, (2^n : ℕ) • y = x := by
  rw [atLevel, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, multiples,
    AddMonoidHom.mem_range]
  rfl

def lower {j n : ℕ} (h : j ≤ n) : Level n →+ Level j :=
  QuotientAddGroup.map (multiples n) (multiples j) (AddMonoidHom.id _) (by
    rintro _ ⟨x,rfl⟩
    obtain ⟨k,hk⟩ := Nat.pow_dvd_pow 2 h
    refine ⟨k • x, ?_⟩
    change (2^j : ℕ) • k • x = (2^n : ℕ) • x
    rw [← mul_smul, hk])

theorem lower_apply {j n : ℕ} (h : j ≤ n) (x : K₂) :
    lower h (atLevel n x) = atLevel j x := rfl

theorem level_one : addOrderOf (atLevel 1 (sym 3 5)) = 2 := by
  apply addOrderOf_eq_prime
  · rw [← map_nsmul]
    exact (level_zero_iff 1 _).mpr ⟨_,rfl⟩
  · intro h
    obtain ⟨y,hy⟩ := (level_zero_iff 1 _).mp h
    have e := congrArg (fun k => (Additive.toMul (Five.pairing.descend k)).val) hy
    simp only [pow_one, two_nsmul, map_add, toMul_add, Units.val_mul, Five.residue] at e
    exact (by decide : ∀ u : ZMod 5, u*u ≠ 2) _ e

theorem level_two_double : (2 : ℕ) • atLevel 2 (sym 3 5) ≠ 0 := by
  rw [← map_nsmul]
  intro h
  obtain ⟨y,hy⟩ := (level_zero_iff 2 _).mp h
  have e := congrArg (fun k => (Additive.toMul (Five.pairing.descend k)).val) hy
  simp only [sq, mul_smul, two_nsmul, map_add, toMul_add, Units.val_mul, Five.residue] at e
  exact (by decide : ∀ u : ZMod 5, u*u*(u*u) ≠ 2*2) _ e

theorem level_order {n : ℕ} (h : 2 ≤ n) : addOrderOf (atLevel n (sym 3 5)) = 4 := by
  apply addOrderOf_eq_prime_pow (p := 2) (n := 1)
  · intro he
    have e := congrArg (lower h) he
    rw [map_nsmul, lower_apply, map_zero] at e
    exact level_two_double e
  · rw [← map_nsmul]
    exact (congrArg (atLevel n) four_kills).trans (map_zero _)

/-- The compatible sequences form a subgroup of the product. -/
def limitGroup : AddSubgroup (∀ n, Level n) where
  carrier := {x | ∀ n, lower (Nat.le_succ n) (x (n+1)) = x n}
  add_mem' := by
    intro x y hx hy n
    rw [Pi.add_apply, Pi.add_apply, map_add, hx n, hy n]
  zero_mem' := fun _ => map_zero _
  neg_mem' := by
    intro x hx n
    rw [Pi.neg_apply, Pi.neg_apply, map_neg, hx n]

def completed : K₂ →+ limitGroup where
  toFun x := ⟨fun n => atLevel n x, fun _ => rfl⟩
  map_zero' := by ext n; exact map_zero (atLevel n)
  map_add' x y := by ext n; exact map_add (atLevel n) x y

theorem completed_order : addOrderOf (completed (sym 3 5)) = 4 := by
  apply addOrderOf_eq_prime_pow (p := 2) (n := 1)
  · intro h
    exact level_two_double (congrArg (fun x : limitGroup => x.val 2) h)
  · rw [← map_nsmul]
    exact (congrArg completed four_kills).trans (map_zero _)

/-- With the target reduced too, the digit rule is well-defined even
at the first two levels where the unreduced rule fails. -/
theorem read_reduced (n a b : ℕ) :
    atLevel n (readDigits n a b) = atLevel n (sym (3^a) (5^b)) := by
  rw [readDigits, ZMod.val_natCast, ZMod.val_natCast, symbol_powers, map_nsmul, map_nsmul]
  have hz : (2^n : ℕ) • atLevel n (sym 3 5) = 0 := by
    rw [← map_nsmul]
    exact (level_zero_iff _ _).mpr ⟨_,rfl⟩
  have he (k : ℕ) : (k % 2^n) • atLevel n (sym 3 5) = k • atLevel n (sym 3 5) := by
    conv_rhs => rw [← Nat.mod_add_div k (2^n), add_smul, Nat.mul_comm (2^n), mul_smul, hz,
      smul_zero, add_zero]
  rw [mul_smul, he b, mul_comm a b, mul_smul, ← he a, ← mul_smul, mul_comm, mul_smul]

end
end Curvy.Steinberg
