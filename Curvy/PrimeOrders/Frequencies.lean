module

public import Curvy.Companions.ThreeSites
import Mathlib.Tactic.FieldSimp

/-! # Shared inputs at u and qu

The profiles and pivot expressions follow §4 of the Beal manuscript.
We prove the real inequalities after valuation transport and give a
finite congruence model separately. No Witt ring is assumed to exist.
-/

@[expose] public section
namespace Curvy.PrimeOrders.Frequencies
noncomputable section

def D (z : ℝ) : ℕ := if 1 ≤ z ∧ z < 2 then 2 else if 2 ≤ z ∧ z < 5 then 1 else 0
def X (z : ℝ) : ℕ := if 1 ≤ z ∧ z < 4 then 2 else 0

variable {q x c d δ u : ℝ}

theorem overlap_D (hu : 1 ≤ u) (hq : 2 ≤ q) :
    D u = 2 ∧ D (q*u) = 1 ↔ u < 2 ∧ q*u < 5 := by
  have h : 2 ≤ q*u := by nlinarith
  simp [D,hu,h,show ¬ q*u < 2 by linarith]
  split <;> simp_all

theorem overlap_X (hu : 1 ≤ u) (hq : 2 ≤ q) :
    X u = 2 ∧ X (q*u) = 2 ↔ q*u < 4 := by
  have h : u ≤ q*u := by nlinarith
  simp [X,hu,hu.trans h]
  exact fun h' => h.trans_lt h'

theorem single (hu : 1 ≤ u) (hq : 5 ≤ q) : D (q*u) = 0 ∧ X (q*u) = 0 := by
  have h : 5 ≤ q*u := by nlinarith
  simp [D,X,show ¬ q*u < 2 by linarith,show ¬ q*u < 4 by linarith,not_lt.mpr h]

def one (x c : ℝ) := min (x/2) (c-x/2)
def two (x c d : ℝ) := min x (min d (2*c-x))
def pair (q x c d : ℝ) :=
  min (min (x/2+c/q) (d-x/2+(c+1)/q))
      (min (3*x/2+2/q) (x/2+d+1/q))

/-- Transport a nonnegative valuation to the next slot, capped at one. -/
def liftCost (q t : ℝ) := min 1 (q*t)

def upper (q x c δ : ℝ) :=
  min (c + liftCost q (x-min x δ)) (q*x + 1 + liftCost q (δ-min x δ)) / q - x/2

private theorem expand (hq : 0 < q) (a b s : ℝ) :
    min x δ + ((a + liftCost q (b-min x δ))/q - s) =
      min (b+a/q-s) (min (x+(a+1)/q-s) (δ+(a+1)/q-s)) := by
  rw [liftCost,add_min,← min_div_div_right hq.le,← min_sub_sub_right,add_min,min_comm]
  congr 1
  · field_simp
    ring
  · rw [min_sub_sub_right,min_add_add_right]
    ring

/-- The lower two readings contribute min x δ once. -/
theorem paired_formula (hq : 0 < q) :
    min x δ + upper q x c δ = pair q x c δ := by
  have h₁ : x/2+c/q ≤ x+(c+1)/q-x/2 := by
    rw [add_div]
    linarith [one_div_pos.mpr hq]
  have h₂ : x/2+δ+1/q ≤ δ+(q*x+1+1)/q-x/2 := by
    rw [add_div, add_div, mul_div_cancel_left₀ _ hq.ne']
    linarith [one_div_pos.mpr hq]
  rw [upper,← min_div_div_right hq.le,← min_sub_sub_right,add_min,
      expand hq,expand hq,pair,
      show x+c/q-x/2 = x/2+c/q by ring,
      show δ+(q*x+1)/q-x/2 = x/2+δ+1/q by field_simp; ring,
      show x+(q*x+1+1)/q-x/2 = 3*x/2+2/q by field_simp; ring]
  rw [← min_assoc (x/2+c/q),min_eq_left h₁, min_left_comm (x/2+δ+1/q), min_eq_left h₂,
    show δ+(c+1)/q-x/2 = δ-x/2+(c+1)/q by ring]

theorem pair_mono (hd : d ≤ δ) : pair q x c d ≤ pair q x c δ := by
  unfold pair
  exact min_le_min (min_le_min le_rfl (by linarith)) (min_le_min le_rfl (by linarith))

/-- A common lower-kernel equation and two transported readings suffice.
The parameters v,w are the two lower valuations before transport. -/
theorem from_kernel (hq : 0 < q) (hd : d ≤ δ) {v w v' w' m : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (balance : x+w = δ+v)
    (tv : liftCost q v ≤ v') (tw : liftCost q w ≤ w')
    (read : min (c+v') (q*x+1+w') ≤ m) :
    pair q x c d ≤ min x δ + (m/q-x/2) := by
  have h₁ : x-min x δ ≤ v := by
    rcases le_total x δ with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have h₂ : δ-min x δ ≤ w := by
    rcases le_total x δ with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  refine (pair_mono hd).trans ?_
  rw [← paired_formula hq, upper]
  gcongr
  exact (min_le_min (add_le_add_right
    ((min_le_min le_rfl (mul_le_mul_of_nonneg_left h₁ hq.le)).trans tv) _)
    (add_le_add_right ((min_le_min le_rfl (mul_le_mul_of_nonneg_left h₂ hq.le)).trans tw) _)).trans read

theorem three_slots :
    min x δ + upper 2 x c δ + upper 4 x c δ =
      pair 2 x c δ + pair 4 x c δ - min x δ := by
  rw [← paired_formula (by norm_num : (0:ℝ)<2),← paired_formula (by norm_num : (0:ℝ)<4)]
  ring

def double (p d : ℝ) := min 0 ((2+(p+1)*d)/p)

/-- Final scalar step for two upper layers at weight zero in the negative branch. -/
theorem double_formula (hq : 0 < q) (ℓ : ℝ) :
    -ℓ + (1+min (q*ℓ-1) (1-ℓ))/q = double q (-ℓ) := by
  rw [add_min,← min_div_div_right hq.le,add_min,double]
  congr 1 <;> field_simp <;> ring

theorem dyadic :
    two 0 0 (-1/2) + one 0 0 / 2 = -1/2 ∧ pair 2 0 0 (-1/2) = 0 ∧
    two 0 0 (-1/2) + two 0 0 (-1/2) / 2 = -3/4 ∧ double 2 (-1/2) = 0 := by
  norm_num [two,one,pair,double,min_def]

end
end Curvy.PrimeOrders.Frequencies
