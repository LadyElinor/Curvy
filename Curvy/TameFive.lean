module

public import Curvy.Steinberg
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # A tame symbol detecting the exact order of {3,5}

Normalize a nonzero 5-adic number to a unit and reduce that unit.
Prove the Steinberg law for arbitrary arguments before restricting
to rational numbers and passing to the quotient.
-/

@[expose] public section
namespace Curvy.Steinberg
noncomputable section

local instance five : Fact (Nat.Prime 5) := ⟨by decide⟩

namespace Five
open Padic

theorem normalized {x : ℚ_[5]} (hx : x ≠ 0) :
    ‖x * (5 : ℚ_[5]) ^ (-x.valuation)‖ = 1 := by
  have hp : ‖(5 : ℚ_[5])‖ = (5 : ℝ)⁻¹ := by simpa using (norm_p (p := 5))
  rw [norm_mul, norm_zpow, norm_eq_zpow_neg_valuation hx, hp, inv_zpow]
  simpa using mul_inv_cancel₀ (show (5 : ℝ) ^ (-x.valuation) ≠ 0 from zpow_ne_zero _ (by norm_num))

open scoped Classical in
def part (x : ℚ_[5]) : ℤ_[5]ˣ :=
  if h : x ≠ 0 then PadicInt.mkUnits (normalized h) else 1

private theorem part_val {x : ℚ_[5]} (hx : x ≠ 0) :
    ((part x : ℤ_[5]) : ℚ_[5]) = x * (5 : ℚ_[5]) ^ (-x.valuation) := by
  rw [part, dite_eq_left hx, PadicInt.mkUnits_eq]

def lead (x : ℚ_[5]) : (ZMod 5)ˣ :=
  Units.map PadicInt.toZMod.toMonoidHom (part x)

variable {x y : ℚ_[5]}

theorem lead_mul (hx : x ≠ 0) (hy : y ≠ 0) : lead (x*y) = lead x * lead y := by
  have h : part (x*y) = part x * part y := by
    apply Units.ext
    apply PadicInt.ext
    rw [part_val (mul_ne_zero hx hy), Units.val_mul, PadicInt.coe_mul, part_val hx,
      part_val hy, valuation_mul hx hy, neg_add, zpow_add₀ (by norm_num : (5 : ℚ_[5]) ≠ 0)]
    ring
  rw [lead, h, map_mul]
  rfl

private theorem val_zero_of_norm (h : ‖x‖ = 1) : x.valuation = 0 := by
  have hx : x ≠ 0 := fun e => by simp [e] at h
  rw [norm_eq_zpow_neg_valuation hx] at h
  have he : (5 : ℝ) ^ (-x.valuation) = (5 : ℝ) ^ (0 : ℤ) := by simpa using h
  exact neg_eq_zero.mp ((zpow_right_inj₀ (by norm_num : (0:ℝ) < 5) (by norm_num)).mp he)

private theorem part_of_norm (h : ‖x‖ = 1) : ((part x : ℤ_[5]) : ℚ_[5]) = x := by
  have hx : x ≠ 0 := fun e => by simp [e] at h
  rw [part_val hx, val_zero_of_norm h, neg_zero, zpow_zero, mul_one]

private theorem near_one (hx : x ≠ 0) (hv : 0 < x.valuation) :
    (1-x).valuation = 0 ∧ lead (1-x) = 1 := by
  have hs : ‖x‖ < 1 := by
    rw [norm_eq_zpow_neg_valuation hx]
    exact zpow_lt_one_of_neg₀ (by norm_num) (neg_neg_of_pos hv)
  have hu : ‖1-x‖ = 1 := by
    rw [sub_eq_add_neg, add_eq_max_of_ne (by simpa using hs.ne'), norm_neg,
      norm_one, max_eq_left hs.le]
  refine ⟨val_zero_of_norm hu, Units.ext ?_⟩
  change PadicInt.toZMod (part (1-x) : ℤ_[5]) = 1
  rw [← sub_eq_zero, ← map_one PadicInt.toZMod, ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
    ← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.norm_coe, PadicInt.coe_sub,
    part_of_norm hu, PadicInt.coe_one, sub_right_comm, sub_self, zero_sub, norm_neg]
  exact hs

def tame (x y : ℚ_[5]) : (ZMod 5)ˣ :=
  (-1)^(x.valuation*y.valuation) * lead y ^ x.valuation / lead x ^ y.valuation

theorem mul_left (hx : x ≠ 0) (hy : y ≠ 0) (z : ℚ_[5]) :
    tame (x*y) z = tame x z * tame y z := by
  simp only [tame, valuation_mul hx hy, lead_mul hx hy, add_mul, zpow_add, mul_zpow,
    div_mul_div_comm]
  ac_rfl

theorem mul_right (x : ℚ_[5]) {z : ℚ_[5]} (hy : y ≠ 0) (hz : z ≠ 0) :
    tame x (y*z) = tame x y * tame x z := by
  simp only [tame, valuation_mul hy hz, lead_mul hy hz, mul_add, zpow_add, mul_zpow,
    div_mul_div_comm]
  ac_rfl

theorem tame_neg (hx : x ≠ 0) : tame x (-x) = 1 := by
  have h : ‖(-1 : ℚ_[5])‖ = 1 := by simp
  have h1 : lead (-1) = -1 := by
    apply Units.ext
    change PadicInt.toZMod (part (-1) : ℤ_[5]) = -1
    have he : (part (-1) : ℤ_[5]) = -1 := PadicInt.ext (by rw [part_of_norm h]; simp)
    rw [he, map_neg, map_one]
  rw [tame, ← neg_one_mul x, lead_mul (by norm_num) hx, valuation_mul (by norm_num) hx,
    val_zero_of_norm h, zero_add, h1, mul_zpow, ← mul_assoc, mul_div_cancel_right,
    ← zpow_add, ← mul_add_one]
  exact (Int.even_mul_succ_self _).neg_one_zpow

theorem sum_one (hx : x ≠ 0) (hy : y ≠ 0) (h : x+y = 1) : tame x y = 1 := by
  have hy' : y = 1-x := by rw [← h, add_sub_cancel_left]
  by_cases hneg : x.valuation < 0
  · have hi : 0 < x⁻¹.valuation := by rw [valuation_inv]; exact neg_pos.mpr hneg
    obtain ⟨hv,hu⟩ := near_one (inv_ne_zero hx) hi
    have he : y = (-x)*(1-x⁻¹) := by rw [hy']; field_simp; ring
    have hn : 1-x⁻¹ ≠ 0 := fun e => hy (by rw [he,e,mul_zero])
    rw [he, mul_right x (neg_ne_zero.mpr hx) hn, tame_neg hx]
    simp [tame, hv, hu]
  by_cases hpos : 0 < x.valuation
  · obtain ⟨hv,hu⟩ := near_one hx hpos
    rw [hy']
    simp [tame, hv, hu]
  have hv : x.valuation = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
  by_cases hpos' : 0 < y.valuation
  · have he : x = 1-y := by rw [← h, add_sub_cancel_right]
    have hu := (near_one hy hpos').2
    rw [← he] at hu
    simp [tame, hv, hu]
  have hy0 : y.valuation = 0 := by
    have hl : ‖y‖ ≤ 1 := by
      rw [hy', sub_eq_add_neg]
      apply (Padic.nonarchimedean _ _).trans
      simp [norm_eq_zpow_neg_valuation hx, hv]
    exact le_antisymm (not_lt.mp hpos') ((norm_le_one_iff_val_nonneg _).mp hl)
  simp [tame, hv, hy0]


def pairing : Pairing (Additive (ZMod 5)ˣ) where
  val x y := Additive.ofMul (tame (x : ℚ_[5]) (y : ℚ_[5]))
  mul_left := by
    intro x y z hx hy _
    rw [Rat.cast_mul, mul_left (by exact_mod_cast hx) (by exact_mod_cast hy), ofMul_mul]
  mul_right := by
    intro x y z _ hy hz
    rw [Rat.cast_mul, mul_right _ (by exact_mod_cast hy) (by exact_mod_cast hz), ofMul_mul]
  sum_one := by
    intro x y hx hy h
    rw [sum_one (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast h), ofMul_one]

/-- The convention ∂(5,u) = ū gives ∂(3,5) = 3⁻¹ = 2 modulo 5. -/
theorem residue :
    (Additive.toMul (pairing.descend (sym 3 5))).val = 2 := by
  rw [pairing.descend_sym (by norm_num) (by norm_num)]
  have h3 : ‖(3 : ℚ_[5])‖ = 1 := by
    simpa using (norm_natCast_eq_one_iff (p := 5) (n := 3)).mpr (by decide)
  have h5 : (5 : ℚ_[5]).valuation = 1 := by simp
  have hu : (lead 3 : ZMod 5) = 3 := by
    have he : (part 3 : ℤ_[5]) = 3 := PadicInt.ext (by rw [part_of_norm h3]; rfl)
    change PadicInt.toZMod (part 3 : ℤ_[5]) = 3
    rw [he, map_ofNat]
  change (tame ((3 : ℚ) : ℚ_[5]) ((5 : ℚ) : ℚ_[5]) : ZMod 5) = 2
  rw [Rat.cast_ofNat, Rat.cast_ofNat, tame, val_zero_of_norm h3, h5]
  simp only [zero_mul, zpow_zero, zpow_one, one_mul, one_div, Units.val_inv_eq_inv_val, hu]
  rw [← one_div, div_eq_iff (by decide : (3 : ZMod 5) ≠ 0)]
  decide

theorem double_ne : (2 : ℕ) • sym 3 5 ≠ 0 := by
  intro h
  have he := congrArg (fun k => (Additive.toMul (pairing.descend k)).val) h
  simp only [two_nsmul, map_add, toMul_add, Units.val_mul, residue, map_zero, toMul_zero,
    Units.val_one] at he
  exact (by decide : (2:ZMod 5) * 2 ≠ 1) he

end Five

theorem exact_order : addOrderOf (sym 3 5) = 4 :=
  addOrderOf_eq_prime_pow (p := 2) (n := 1) Five.double_ne four_kills

end
end Curvy.Steinberg
