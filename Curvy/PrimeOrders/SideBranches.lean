module

public import Curvy.PrimeOrders.FibreMean

/-! # The two unmeasured terms on X

At a prime of either unmeasured term, one of r and 1/r is small.
Its norm determines the input to the zero-weight integral. The proof
counts the three roots on every branch and evaluates all twelve tests.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX
open Polynomial Finset Isolated ThreeSites

variable {p : ℕ} [Fact p.Prime] {i b r u : PadicAlgCl p} {m : ℕ}

theorem side_units (hi : i^2 = -1) (hu : u ∈ points i r)
    (hr : ‖r‖ < 1 ∨ ‖r⁻¹‖ < 1) (hne : r ≠ 0) : ‖u‖ = 1 := by
  apply unit_cube
  rw [(mem_nthRootsFinset (by decide : 0 < 3) _).mp hu,twist,norm_mul,unit_i hi,one_mul]
  rcases hr with h|h
  · rw [norm_div,plus_unit h,minus_unit h,div_one]
  · have e : (1+r)/(1-r) = -((1+r⁻¹)/(1-r⁻¹)) := by
      rw [show 1+r = r*(1+r⁻¹) by rw [mul_add,mul_inv_cancel₀ hne]; ring,
          show 1-r = -(r*(1-r⁻¹)) by rw [mul_sub,mul_inv_cancel₀ hne]; ring,
          div_neg_eq_neg_div,mul_div_mul_left _ _ hne]
    rw [e,norm_neg,norm_div,plus_unit h,minus_unit h,div_one]

theorem quarter_order (hp : 5 ≤ p) (hr : r^4 = b)
    (hb : ‖b‖ = distance p m) : order p ‖r‖ = (m:ℝ)/4 := by
  have e := read_order hp m
  rw [← hb,← hr,norm_pow,order,Real.log_pow] at e
  push_cast at e
  unfold order
  rw [show -(4*Real.log ‖r‖) / L p = 4*(-Real.log ‖r‖ / L p) by ring] at e
  linarith

/-- The small coordinate may be the inverse fourth root. -/
def sideTest (r : PadicAlgCl p) : ℝ :=
  gain 0 0 (min 0 (order p (min ‖r‖ ‖r⁻¹‖)-1)) 0

theorem side_value (hp : 5 ≤ p) (hm : 3 ≤ m) (hr : r^4 = b)
    (hb : ‖b‖ = distance p m ∨ ‖b⁻¹‖ = distance p m) :
    (‖r‖ < 1 ∨ ‖r⁻¹‖ < 1) ∧ sideTest r = if m = 3 then -1/8 else 0 := by
  have hl := (dist_bounds hp (show 0 < m by omega)).2
  have root {a x : PadicAlgCl p} (hx : x^4 = a) (ha : ‖a‖ = distance p m) :
      ‖x‖ < 1 := by
    rw [← ha,← hx,norm_pow] at hl
    exact lt_of_not_ge (fun h => hl.not_ge (one_le_pow₀ h))
  have hne : b ≠ 0 := by
    rintro rfl
    have h := (dist_bounds hp (show 0 < m by omega)).1
    simp [h.ne] at hb
  have hr₀ : 0 < ‖r‖ := norm_pos_iff.mpr fun he => hne (by rw [← hr,he]; norm_num)
  unfold sideTest
  rcases hb with h|h
  · have hl' := root hr h
    refine ⟨Or.inl hl',?_⟩
    rw [min_eq_left (hl'.trans (by rw [norm_inv];exact (one_lt_inv₀ hr₀).mpr hl')).le,
      quarter_order hp hr h,unmeasured 0 hm]
  · have hr' : (r⁻¹)^4 = b⁻¹ := by rw [inv_pow,hr]
    have hl' := root hr' h
    refine ⟨Or.inr hl',?_⟩
    have hh := (inv_lt_one₀ hr₀).mp (by rwa [norm_inv] at hl')
    rw [min_eq_right (hl'.trans hh).le,
      quarter_order hp hr' h,unmeasured 0 hm]

def sideAverage (i b : PadicAlgCl p) :=
  (∑ r ∈ nthRootsFinset 4 b, ∑ _u ∈ points i r, sideTest r) / 12

theorem side_average (hp : 5 ≤ p) (hi : i^2 = -1) (hm : 3 ≤ m)
    (h₀ : b ≠ 0) (h₁ : b ≠ 1) (hb : ‖b‖ = distance p m ∨ ‖b⁻¹‖ = distance p m) :
    sideAverage i b = if m = 3 then -1/8 else 0 := by
  let loss : ℝ := if m = 3 then -1/8 else 0
  have e : ∀ r ∈ nthRootsFinset 4 b, (∑ _u ∈ points i r, sideTest r) = 3*loss := by
    intro r hr
    rw [sum_const,three_points hi h₁ hr,nsmul_eq_mul,
      (side_value hp hm ((mem_nthRootsFinset (by decide) _).mp hr) hb).2]
    norm_num [loss]
  rw [sideAverage,sum_congr rfl e,sum_const,count (by decide) h₀,nsmul_eq_mul]
  unfold loss
  push_cast
  ring

end Curvy.PrimeOrders.LocalX
end
