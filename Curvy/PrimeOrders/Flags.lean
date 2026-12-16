module

public import Curvy.PrimeOrders.Covers
import Mathlib.Tactic.LinearCombination

/-! # The two triangles and their six rational flags -/

@[expose] public section
namespace Curvy.PrimeOrders.Covers
open Complex Polynomial

theorem six_vertices : (nthRootsFinset 6 (1 : ℂ)).card = 6 :=
  root_count (by decide) one_ne_zero

theorem triangles (u : ℂ) : u^6 = 1 ↔ u^3 = 1 ∨ u^3 = -1 := by
  rw [show 6 = 3*2 from rfl,pow_mul,sq_eq_one_iff]

/-- On D the two triangles lie above zero and infinity respectively. -/
theorem triangles_D (u : ℂ) :
    u^6 = 1 ↔ (u^3 - 1)^2 = 0 ∨ (u^3 + 1)^2 = 0 := by
  rw [triangles]
  simp [sub_eq_zero,eq_neg_iff_add_eq_zero]

/-- The extra affine solution over one is zero, with a cubic factor. -/
theorem factor_X (u : ℂ) :
    (u^3-I)^4 - (u^3+I)^4 = -8*I*u^3*(u^6-1) := by
  linear_combination -8*I*u^3 * Complex.I_sq

theorem triangles_X (u : ℂ) :
    (u^3-I)^4 = (u^3+I)^4 ↔ u = 0 ∨ u^6 = 1 := by
  rw [← sub_eq_zero,factor_X]
  simp [I_ne_zero,sub_eq_zero]

/-- Equality of two projective lines represented by their rows. -/
def flag (ζ u : ℂ) (a b : ℤ) : Prop :=
  (1-u)*(b : ℂ) = (ζ-ζ^2*u)*(a : ℂ)

variable {ζ u : ℂ}

theorem separates (hζ : ζ^2+ζ+1 = 0) (u v : ℂ) :
    (1-u)*(ζ-ζ^2*v) = (1-v)*(ζ-ζ^2*u) ↔ u = v := by
  have h : ζ^2-ζ ≠ 0 := by
    intro e
    have h₁ : 2*ζ+1 = 0 := by linear_combination hζ - e
    have h₂ : (3 : ℂ) = 0 := by linear_combination 4*hζ - (2*ζ+1)*h₁
    norm_num at h₂
  constructor
  · intro he
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (ζ^2-ζ)*(u-v) = 0 by linear_combination he)).resolve_left h
  · rintro rfl
    rfl

private theorem split (hζ : ζ^2+ζ+1 = 0) (h : u^3 = 1) :
    u = 1 ∨ u = ζ ∨ u = ζ^2 := by
  have he : (u-1)*((u-ζ)*(u-ζ^2)) = 0 := by
    linear_combination h + (u-1)*(ζ-1-u)*hζ
  simpa only [mul_eq_zero,sub_eq_zero] using he

/-- In L(U) coordinates the hexagon lands on the six displayed rational lines. -/
theorem rational_flags (hζ : ζ^2+ζ+1 = 0) (hu : u^6 = 1) :
    flag ζ u 0 1 ∨ flag ζ u 1 (-1) ∨ flag ζ u 1 0 ∨
    flag ζ u 2 (-1) ∨ flag ζ u 1 1 ∨ flag ζ u 1 (-2) := by
  have hc : ζ^3 = 1 := by linear_combination (ζ-1)*hζ
  have hd : ζ^4 = ζ := by linear_combination ζ * hc
  rcases (triangles u).mp hu with h|h
  · rcases split hζ h with rfl|rfl|rfl
    · exact Or.inl (by simp [flag])
    · right; left; unfold flag; push_cast; linear_combination hc
    · right; right; left; unfold flag; push_cast; linear_combination hd
  · have hn : (-u)^3 = 1 := by rw [neg_pow, h]; norm_num
    rcases split hζ hn with he|he|he
    · rw [neg_eq_iff_eq_neg.mp he]
      right; right; right; left; unfold flag; push_cast; linear_combination -2*hζ
    · rw [neg_eq_iff_eq_neg.mp he]
      right; right; right; right; left; unfold flag; push_cast; linear_combination -hc
    · rw [neg_eq_iff_eq_neg.mp he]
      right; right; right; right; right; unfold flag; push_cast
      linear_combination -hd - 2*hζ

end Curvy.PrimeOrders.Covers
