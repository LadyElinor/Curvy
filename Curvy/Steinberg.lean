module

public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # Degree two over the rationals

Use the defining presentation of Milnor K₂, in additive notation.
Only pairs of units generate the group. The map on all rationals is
extended by zero for convenience at zero arguments.
-/

@[expose] public section
namespace Curvy.Steinberg
noncomputable section

abbrev Words := FreeAbelianGroup (ℚˣ × ℚˣ)

def letter (x y : ℚ) : Words :=
  if h : x ≠ 0 ∧ y ≠ 0 then
    FreeAbelianGroup.of (Units.mk0 x h.1, Units.mk0 y h.2)
  else 0

inductive Relation : Words → Prop
  | left (x y z : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
      Relation (letter (x*y) z - (letter x z + letter y z))
  | right (x y z : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
      Relation (letter x (y*z) - (letter x y + letter x z))
  | stein (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (hs : x + y = 1) :
      Relation (letter x y)

def relations : AddSubgroup Words := AddSubgroup.closure {w | Relation w}

abbrev K₂ := Words ⧸ relations

def sym (x y : ℚ) : K₂ := QuotientAddGroup.mk' relations (letter x y)

private theorem kill {w : Words} (h : Relation w) :
    QuotientAddGroup.mk' relations w = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure h)

variable {x y z : ℚ}

theorem left (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    sym (x*y) z = sym x z + sym y z := by
  simpa only [map_sub, map_add, sub_eq_zero, sym] using kill (.left x y z hx hy hz)

theorem right (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    sym x (y*z) = sym x y + sym x z := by
  simpa only [map_sub, map_add, sub_eq_zero, sym] using kill (.right x y z hx hy hz)

theorem stein (hx : x ≠ 0) (hy : y ≠ 0) (hs : x + y = 1) : sym x y = 0 :=
  kill (.stein x y hx hy hs)

theorem div_left (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    sym (x/y) z = sym x z - sym y z := by
  rw [eq_sub_iff_add_eq, ← left (div_ne_zero hx hy) hy hz, div_mul_cancel₀ _ hy]

theorem div_right (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    sym x (y/z) = sym x y - sym x z := by
  rw [eq_sub_iff_add_eq, ← right hx (div_ne_zero hy hz) hz, div_mul_cancel₀ _ hz]

variable {A : Type*} [AddCommGroup A]

/-- A detector must respect all defining relations over ℚ. -/
structure Pairing (A : Type*) [AddCommGroup A] where
  val : ℚ → ℚ → A
  mul_left : ∀ {x y z}, x ≠ 0 → y ≠ 0 → z ≠ 0 → val (x*y) z = val x z + val y z
  mul_right : ∀ {x y z}, x ≠ 0 → y ≠ 0 → z ≠ 0 → val x (y*z) = val x y + val x z
  sum_one : ∀ {x y}, x ≠ 0 → y ≠ 0 → x + y = 1 → val x y = 0

def Pairing.read (P : Pairing A) : Words →+ A :=
  FreeAbelianGroup.lift fun w => P.val w.1 w.2

theorem Pairing.read_letter (P : Pairing A) (hx : x ≠ 0) (hy : y ≠ 0) :
    P.read (letter x y) = P.val x y := by
  rw [letter, dite_eq_left ⟨hx, hy⟩, read, FreeAbelianGroup.lift_apply_of]
  rfl

def Pairing.descend (P : Pairing A) : K₂ →+ A :=
  QuotientAddGroup.lift relations P.read (by
    apply (AddSubgroup.closure_le _).2
    intro w hw
    change P.read w = 0
    change Relation w at hw
    cases hw with
    | left x y z hx hy hz =>
      rw [map_sub, map_add, P.read_letter (mul_ne_zero hx hy) hz,
        P.read_letter hx hz, P.read_letter hy hz, P.mul_left hx hy hz, sub_self]
    | right x y z hx hy hz =>
      rw [map_sub, map_add, P.read_letter hx (mul_ne_zero hy hz),
        P.read_letter hx hy, P.read_letter hx hz, P.mul_right hx hy hz, sub_self]
    | stein x y hx hy hs => rw [P.read_letter hx hy, P.sum_one hx hy hs])

theorem Pairing.descend_sym (P : Pairing A) (hx : x ≠ 0) (hy : y ≠ 0) :
    P.descend (sym x y) = P.val x y := by
  change P.read (letter x y) = _
  exact P.read_letter hx hy

/-- The additive relation 3/5 + 2/5 = 1 couples the two odd primes to 2. -/
theorem three_five_relation : sym 3 5 = sym 3 2 + sym 5 2 := by
  have h := stein (x := 3/5) (y := 2/5) (by norm_num) (by norm_num) (by norm_num)
  have g := stein (x := 1/5) (y := 4/5) (by norm_num) (by norm_num) (by norm_num)
  have ho : sym 1 (4/5) = 0 := by
    simpa using (left (x := 1) (y := 1) (z := 4/5) (by norm_num) (by norm_num) (by norm_num))
  rw [div_left (by norm_num) (by norm_num) (by norm_num), ho,
    div_right (by norm_num) (by norm_num) (by norm_num),
    show (4 : ℚ) = 2*2 by norm_num, right (by norm_num) (by norm_num) (by norm_num),
    zero_sub, neg_eq_zero, sub_eq_zero] at g
  rw [div_left (by norm_num) (by norm_num) (by norm_num),
    div_right (by norm_num) (by norm_num) (by norm_num),
    div_right (by norm_num) (by norm_num) (by norm_num), ← g, sub_eq_zero] at h
  rw [sub_eq_iff_eq_add.mp h]
  abel

theorem four_kills : (4 : ℕ) • sym 3 5 = 0 := by
  have h3 := stein (x := 3) (y := -2) (by norm_num) (by norm_num) (by norm_num)
  have h5 := stein (x := 5) (y := -4) (by norm_num) (by norm_num) (by norm_num)
  have a : sym 3 2 + sym 3 2 = 0 := by
    rw [← right (by norm_num) (by norm_num) (by norm_num),
      show (2:ℚ)*2 = (-2)*(-2) by norm_num,
      right (by norm_num) (by norm_num) (by norm_num), h3, add_zero]
  have b : (sym 5 2 + sym 5 2) + (sym 5 2 + sym 5 2) = 0 := by
    rw [← right (by norm_num) (by norm_num) (by norm_num),
      ← right (by norm_num) (by norm_num) (by norm_num),
      show (2:ℚ)*2*(2*2) = (-4)*(-4) by norm_num,
      right (by norm_num) (by norm_num) (by norm_num), h5, add_zero]
  rw [three_five_relation, show 4 = 2 * 2 by decide, mul_smul, smul_add,
    two_nsmul (sym 3 2), a, zero_add, two_nsmul (sym 5 2), two_nsmul, b]

theorem rational_vanishes [Module ℚ A] (f : K₂ →+ A) : f (sym 3 5) = 0 := by
  have h := congrArg f four_kills
  rw [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul ℚ] at h
  have e := congrArg (fun x : A => (1/4 : ℚ) • x) h
  simpa only [smul_smul, show (1/4 : ℚ) * ((4 : ℕ) : ℚ) = 1 by norm_num, one_smul, smul_zero] using e

end
end Curvy.Steinberg
