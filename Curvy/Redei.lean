module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FieldSimp

/-! # Pairwise splitting and a third prime

Use the normalized norm solution (-11,4,1) for 5 and 41. The finite
field calculation includes both choices of the first square root.
The identification with the global Rédei extension is explained
separately in the proof guide.
-/

@[expose] public section
namespace Curvy.Redei

theorem norm_solution :
    (-11 : ℤ)^2 - 5*4^2 = 41*1^2 ∧ (-11 - 4 : ℤ) % 4 = 1 ∧
    (4 : ℤ) % 2 = 0 ∧ Nat.gcd (Nat.gcd 11 4) 1 = 1 := by decide

def alpha {K : Type*} [CommRing K] (r : K) : K := -11 + 4*r

theorem conjugate_product {K : Type*} [CommRing K] {r : K} (hr : r^2 = 5) :
    alpha r * alpha (-r) = 41 := by
  unfold alpha
  linear_combination -16 * hr

def squareMod (a p : ℕ) : Prop := ∃ r : ZMod p, r^2 = a

/-- All six directed quadratic residue tests have sign +1. -/
def pairs (q : ℕ) : Prop :=
  squareMod 5 41 ∧ squareMod 41 5 ∧ squareMod 5 q ∧ squareMod q 5 ∧
    squareMod 41 q ∧ squareMod q 41

def splits (q : ℕ) : Prop :=
  ∃ r s z : ZMod q, r^2 = 5 ∧ s^2 = 41 ∧ z^2 = alpha r

theorem inputs :
    Nat.Prime 5 ∧ Nat.Prime 41 ∧ Nat.Prime 61 ∧ Nat.Prime 241 ∧
    5 % 4 = 1 ∧ 41 % 4 = 1 ∧ 61 % 4 = 1 ∧ 241 % 4 = 1 := by norm_num

theorem pairs61 : pairs 61 :=
  ⟨⟨13, by decide⟩, ⟨1, by decide⟩, ⟨26, by decide⟩,
    ⟨1, by decide⟩, ⟨23, by decide⟩, ⟨15, by decide⟩⟩

theorem pairs241 : pairs 241 :=
  ⟨⟨13, by decide⟩, ⟨1, by decide⟩, ⟨103, by decide⟩,
    ⟨1, by decide⟩, ⟨102, by decide⟩, ⟨6, by decide⟩⟩

local instance p61 : Fact (Nat.Prime 61) := ⟨by decide⟩
local instance p241 : Fact (Nat.Prime 241) := ⟨inputs.2.2.2.1⟩

theorem values61 (r : ZMod 61) (hr : r^2 = 5) :
    (r = 26 ∧ alpha r = 32) ∨ (r = 35 ∧ alpha r = 7) := by
  rw [show (5 : ZMod 61) = 26^2 by decide, sq_eq_sq_iff_eq_or_eq_neg] at hr
  rcases hr with rfl | rfl <;> decide

theorem values241 (r : ZMod 241) (hr : r^2 = 5) :
    (r = 103 ∧ alpha r = 160) ∨ (r = 138 ∧ alpha r = 59) := by
  rw [show (5 : ZMod 241) = 103^2 by decide, sq_eq_sq_iff_eq_or_eq_neg] at hr
  rcases hr with rfl | rfl <;> decide

theorem sign61 (r : ZMod 61) (hr : r^2 = 5) : alpha r ^ 30 = -1 := by
  rcases values61 r hr with ⟨_,h⟩ | ⟨_,h⟩ <;> rw [h] <;> decide

theorem sign241 (r : ZMod 241) (hr : r^2 = 5) : alpha r ^ 120 = 1 := by
  rcases values241 r hr with ⟨_,h⟩ | ⟨_,h⟩ <;> rw [h] <;> decide

/-- The 61st power changes the sign of the last radical in every extension. -/
theorem frobenius61 {K : Type*} [Field K] (f : ZMod 61 →+* K)
    {r : ZMod 61} (hr : r^2 = 5) {z : K} (hz : z^2 = f (alpha r)) :
    z^61 = -z := by
  rw [show 61 = 2*30+1 by decide, pow_succ, pow_mul, hz, ← map_pow,
    sign61 r hr, map_neg, map_one, neg_one_mul]

theorem frobenius241 {K : Type*} [Field K] (f : ZMod 241 →+* K)
    {r : ZMod 241} (hr : r^2 = 5) {z : K} (hz : z^2 = f (alpha r)) :
    z^241 = z := by
  rw [show 241 = 2*120+1 by decide, pow_succ, pow_mul, hz, ← map_pow,
    sign241 r hr, map_one, one_mul]

theorem nonsplit61 : ¬ splits 61 := by
  rintro ⟨r,s,z,hr,_,hz⟩
  have h := frobenius61 (RingHom.id _) hr hz
  rw [ZMod.pow_card] at h
  have h0 : z = 0 := (mul_eq_zero.mp (show 2*z = 0 by
    rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]; exact h)).resolve_left (by decide)
  have he := sign61 r hr
  rw [← hz, h0] at he
  exact (by decide : ((0 : ZMod 61)^2)^30 ≠ -1) he

theorem split241 : splits 241 := ⟨103,102,94,by decide,by decide,by decide⟩

def profile (q : ℕ) : List Prop :=
  [squareMod 5 41, squareMod 41 5, squareMod 5 q, squareMod q 5,
    squareMod 41 q, squareMod q 41]

theorem same_profile : profile 61 = profile 241 := by
  obtain ⟨_,_,a,b,c,d⟩ := pairs61
  obtain ⟨_,_,e,f,g,h⟩ := pairs241
  simp only [profile,a,b,c,d,e,f,g,h]

/-- Even the ordered list of six signs does not determine the splitting test. -/
theorem no_pair_rule :
    ¬ ∃ F : List Prop → Prop, ∀ q : ℕ, (q = 61 ∨ q = 241) → (F (profile q) ↔ splits q) := by
  rintro ⟨F,h⟩
  have ht := (h 241 (Or.inr rfl)).mpr split241
  rw [← same_profile] at ht
  exact nonsplit61 ((h 61 (Or.inl rfl)).mp ht)

section
variable {K : Type*} [Field K]

/-- An algebraic model of the three square roots, over a field where
the last two roots are nonzero. -/
structure Roots (K : Type*) [Field K] where
  r : K
  s : K
  z : K
  hr : r^2 = 5
  hs : s^2 = 41
  hz : z^2 = alpha r
  ns : s ≠ 0
  nz : z ≠ 0

def changeFirst (w : Roots K) : Roots K where
  r := -w.r
  s := w.s
  z := w.s / w.z
  hr := by rw [neg_sq, w.hr]
  hs := w.hs
  hz := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 w.nz), w.hs, w.hz, mul_comm,
      conjugate_product w.hr]
  ns := w.ns
  nz := div_ne_zero w.ns w.nz

def changeSecond (w : Roots K) : Roots K where
  r := w.r
  s := -w.s
  z := w.z
  hr := w.hr
  hs := by rw [neg_sq, w.hs]
  hz := w.hz
  ns := neg_ne_zero.mpr w.ns
  nz := w.nz

theorem first_involutive : Function.Involutive (changeFirst (K := K)) := by
  rintro ⟨r,s,z,hr,hs,hz,ns,nz⟩
  simp only [changeFirst, neg_neg]
  congr 1
  field_simp

theorem second_involutive : Function.Involutive (changeSecond (K := K)) := by
  rintro ⟨r,s,z,hr,hs,hz,ns,nz⟩
  simp [changeSecond]

/-- The two sign changes commute on the first two roots. Their
commutator flips the third root. -/
theorem commutator (w : Roots K) :
    let u := changeFirst (changeSecond (changeFirst (changeSecond w)))
    u.r = w.r ∧ u.s = w.s ∧ u.z = -w.z := by
  simp only [changeFirst, changeSecond, neg_neg, true_and]
  have hs := w.ns
  have hz := w.nz
  field_simp

end

/-- In characteristic 61 there is an actual tuple where Frobenius
acts by the commutator and has exact period two on the last root. -/
theorem commutator_at_61 :
    ∃ w : Roots (AlgebraicClosure (ZMod 61)),
      let u := changeFirst (changeSecond (changeFirst (changeSecond w)))
      w.r^61 = u.r ∧ w.s^61 = u.s ∧ w.z^61 = u.z ∧ w.z^61 ≠ w.z ∧ (w.z^61)^61 = w.z := by
  let f := algebraMap (ZMod 61) (AlgebraicClosure (ZMod 61))
  have hr : (26 : ZMod 61)^2 = 5 := by decide
  have hs : (23 : ZMod 61)^2 = 41 := by decide
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (f (alpha 26)) (by decide : 0 < 2)
  have nz : z ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hz
    exact (by decide : alpha (26 : ZMod 61) ≠ 0) (f.injective (hz.symm.trans (map_zero f).symm))
  let w : Roots (AlgebraicClosure (ZMod 61)) :=
    ⟨f 26, f 23, z, by rw [← map_pow, hr, map_ofNat], by rw [← map_pow, hs, map_ofNat],
      by simpa only [alpha, map_add, map_mul, map_neg, map_ofNat] using hz,
      fun h => (by decide : (23 : ZMod 61) ≠ 0) (f.injective (h.trans (map_zero f).symm)), nz⟩
  have hf : w.z^61 = -w.z := frobenius61 f hr hz
  have hn : -w.z ≠ w.z := by
    intro he
    have htwo : f 2 ≠ 0 :=
      fun h => (by decide : (2 : ZMod 61) ≠ 0) (f.injective (h.trans (map_zero f).symm))
    apply mul_ne_zero htwo w.nz
    rw [map_ofNat, two_mul, ← sub_neg_eq_add, he, sub_self]
  obtain ⟨a,b,c⟩ := commutator w
  refine ⟨w, ?_, ?_, hf.trans c.symm, ne_of_eq_of_ne hf hn, ?_⟩
  · rw [a]
    exact (map_pow f 26 61).symm.trans (congrArg f (ZMod.pow_card 26))
  · rw [b]
    exact (map_pow f 23 61).symm.trans (congrArg f (ZMod.pow_card 23))
  · rw [hf, (show Odd 61 from ⟨30,rfl⟩).neg_pow, hf, neg_neg]

end Curvy.Redei
