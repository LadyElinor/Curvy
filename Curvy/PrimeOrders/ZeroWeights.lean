module

public import Curvy.PrimeOrders.FlagBounds

/-! # First-order bounds at the unweighted points of X

At the two outer branches of a measured prime, choose U or its inverse.
For an unmeasured prime, first choose the smaller fourth-root coordinate
and use its norm in the bound for U. The same coefficient laws suffice.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Coefficients
open ThreeSites Polynomial

variable {p : ℕ} [Fact p.Prime] {d : Coefficients p}
  {x i r u : PadicAlgCl p} {m : ℕ}

private theorem reverse (h : x ≠ 0) (a : ‖d.L x‖ ≤ (p:ℝ)) :
    ‖d.L x⁻¹‖ ≤ (p:ℝ) := by
  rw [← one_div]
  exact div (one_le p) one_ne_zero h (d.one.trans (one_le p)) a

private theorem small_cube (hp : 5 ≤ p) (hm : 3 ≤ m) (h : ‖x^3‖ = distance p m)
    (a : ‖d.L (x^3)‖ ≤ (p:ℝ)) : d.Good 1 x := by
  have hp' : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn : x ≠ 0 := by
    rintro rfl
    have := (dist_bounds hp (show 0 < m by omega)).1
    simp [this.ne] at h
  have hl : ‖x‖ ≤ (p:ℝ)⁻¹ := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [← norm_pow,h,distance,inv_pow]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hp'.le hm)
  have hc := root (one_le p) hn (k:=3) (by simpa using unit_three hp) a
  refine ⟨hl.trans (inv_lt_one_of_one_lt₀ hp').le,?_⟩
  rw [norm_D]
  exact (mul_le_mul hl hc (norm_nonneg _) (by positivity)).trans
    (inv_mul_cancel₀ (by positivity : (p:ℝ) ≠ 0)).le

/-- The outer pair of branches also supplies integral first coefficients. -/
theorem outer_points (d : Coefficients p) (hp : 5 ≤ p) (t : Triple)
    (hm : 3 ≤ t.c.factorization p) (hi : i^2 = -1)
    (hr : r^4 = base t p) (ha : ‖r-1‖ < 1) :
    (∀ u ∈ points i r, d.Good 1 u⁻¹) ∧
    (∀ u ∈ points i (-r), d.Good 1 u) := by
  have hc := ((Fact.out : p.Prime).dvd_iff_one_le_factorization t.hc.ne').mpr
    (show 1 ≤ t.c.factorization p by omega)
  have hn : r ≠ 1 := fun h =>
    (base_regular t).2 (by rw [← hr,h,one_pow])
  have he : ‖r-1‖ = distance p (t.c.factorization p) := by
    rw [← fourth hp ha,hr,displacement t hc]
  obtain ⟨hg,hl⟩ := d.near_four hp t hc (one_le p) (d.integer t.hc.ne') hr ha
  have h₁ : ‖1+r‖ = 1 := perturb (unit_two hp) (by rwa [show 1+r-2 = r-1 by ring])
  have h₂ := sub_ne_zero.mpr hn.symm
  have h₃ : ‖d.L (1-r)‖ ≤ (p:ℝ) := by
    rw [show 1-r = (r-1)*(-1) by ring]
    exact scale_by_unit (one_le p) (sub_ne_zero.mpr hn) hl ((d.unit le_rfl).neg hp le_rfl) (by simp)
  have h₄ := (((d.unit le_rfl).add hg le_rfl).log h₁).trans (one_le p)
  have h₅ := ((d.sign hp hi).log (unit_i hi)).trans (one_le p)
  obtain ⟨h₆,h₇⟩ := outer hp hi ha
  constructor
  · intro u hu
    have h := (mem_nthRootsFinset (by decide : 0 < 3) _).mp hu
    apply small_cube hp hm
    · rw [inv_pow,h,norm_inv,h₆,inv_inv,he]
    rw [inv_pow,h,twist]
    have h₀ := div_ne_zero (nz h₁) h₂
    exact reverse (mul_ne_zero (i_ne_zero hi) h₀)
      (mul (one_le p) (i_ne_zero hi) h₀ h₅ (div (one_le p) (nz h₁) h₂ h₄ h₃))
  · intro u hu
    have h := (mem_nthRootsFinset (by decide : 0 < 3) _).mp hu
    apply small_cube hp hm
    · rw [h,h₇,he]
    rw [h,twist,sub_neg_eq_add,← sub_eq_add_neg]
    exact mul (one_le p) (i_ne_zero hi) (div_ne_zero h₂ (nz h₁)) h₅
      (div (one_le p) h₂ (nz h₁) h₃ h₄)

theorem side_point (d : Coefficients p) (hp : 5 ≤ p) (t : Triple)
    (hi : i^2 = -1) (hr : r^4 = base t p) (hu : u ∈ points i r)
    (hs : ‖r‖ < 1 ∨ ‖r⁻¹‖ < 1) :
    d.Good (max 1 ((p:ℝ)*min ‖r‖ ‖r⁻¹‖)) u := by
  have hr₀ : r ≠ 0 := fun h => (base_regular t).1 (by rw [← hr,h];norm_num)
  have hl : ‖d.L r‖ ≤ (p:ℝ) := by
    apply fourth_root hp (one_le p) hr₀
    rw [hr,base,← neg_one_mul]
    have ha : (t.a : PadicAlgCl p) ≠ 0 := by exact_mod_cast t.ha.ne'
    have hb : (t.b : PadicAlgCl p) ≠ 0 := by exact_mod_cast t.hb.ne'
    exact div (one_le p) (mul_ne_zero (by norm_num) ha) hb
      (mul (one_le p) (by norm_num) ha ((d.minus_one hp).trans (one_le p))
        (d.integer t.ha.ne')) (d.integer t.hb.ne')
  have aux (x : PadicAlgCl p) (hx : ‖x‖ < 1) (h : ‖d.L x‖ ≤ (p:ℝ)) :
      d.Good (max 1 ((p:ℝ)*‖x‖)) (twist i x) := by
    let R := max 1 ((p:ℝ)*‖x‖)
    have hR : 1 ≤ R := le_max_left _ _
    have g : d.Good R x := by
      refine ⟨hx.le,?_⟩
      rw [norm_D,mul_comm]
      exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (le_max_right _ _)
    exact ((d.sign hp hi).mono hR).mul (((d.unit hR).add g hR).div
      ((d.unit hR).sub g hp hR) (minus_unit hx) hR) hR
  apply cube_root hp (le_max_left _ _) (by rw [norm_pow,side_units hi hu hs hr₀,one_pow])
  rw [(mem_nthRootsFinset (by decide : 0 < 3) _).mp hu]
  have hr' := norm_pos_iff.mpr hr₀
  rcases hs with hs|hs
  · rw [min_eq_left (hs.trans (by rw [norm_inv];exact (one_lt_inv₀ hr').mpr hs)).le]
    exact aux r hs hl
  · have hh := (inv_lt_one₀ hr').mp (by rwa [norm_inv] at hs)
    have he : twist i r = -twist i r⁻¹ := by
      rw [twist,twist,show 1+r = r*(1+r⁻¹) by rw [mul_add,mul_inv_cancel₀ hr₀]; ring,
        show 1-r = -(r*(1-r⁻¹)) by rw [mul_sub,mul_inv_cancel₀ hr₀]; ring,
        div_neg_eq_neg_div,mul_div_mul_left _ _ hr₀,mul_neg]
    rw [min_eq_right (hs.trans hh).le,he]
    exact (aux _ hs (reverse hr₀ hl)).neg hp (le_max_left _ _)

end Curvy.PrimeOrders.LocalX.Coefficients
end
