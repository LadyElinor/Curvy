module

public import Curvy.PrimeOrders.Coefficients
public import Curvy.PrimeOrders.LocalArithmetic
import Mathlib.Tactic.LinearCombination

/-! # First-order bounds for the fourth-root parameter

A logarithmic bound propagates through a prime-to-p root. At the root
near 1, factor the displacement before taking the coefficient. Ordinary
subtraction alone would lose the full depth.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Coefficients
open ThreeSites

variable {p : ℕ} [Fact p.Prime] {d : Coefficients p}
  {x y i r : PadicAlgCl p} {R : ℝ}

theorem one_le (p : ℕ) [Fact p.Prime] : (1:ℝ) ≤ p :=
  by exact_mod_cast (Fact.out : p.Prime).one_lt.le

theorem nz (hx : ‖x‖ = 1) : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)

theorem sign (d : Coefficients p) (hp : 5 ≤ p) (hi : i^2 = -1) : d.Good 1 i := by
  refine of_log (unit_i hi).le (root le_rfl (i_ne_zero hi) (k:=2)
    (by simpa using unit_two hp) ?_)
  rw [hi]
  exact d.minus_one hp

theorem cube_root (hp : 5 ≤ p) (hR : 1 ≤ R) (hx : ‖x^3‖ = 1)
    (a : d.Good R (x^3)) : d.Good R x :=
  of_log (unit_cube hx).le (root hR (nz (unit_cube hx)) (k:=3)
    (by simpa using unit_three hp) (a.log hx))

theorem fourth_root (hp : 5 ≤ p) (hR : 1 ≤ R) (hx : x ≠ 0)
    (a : ‖d.L (x^4)‖ ≤ R) : ‖d.L x‖ ≤ R := by
  apply root hR hx (k:=4) _ a
  exact unit_nat (fun h => (by omega : ¬p ≤ 4) (Nat.le_of_dvd (by decide) h))

theorem scale_by_unit (hR : 1 ≤ R) (hx : x ≠ 0) (h : ‖d.L x‖ ≤ R) (a : d.Good 1 y)
    (hy : ‖y‖ = 1) : ‖d.L (x*y)‖ ≤ R :=
  mul hR hx (nz hy) h ((a.log hy).trans hR)

theorem cancel_unit (hR : 1 ≤ R) (hx : x ≠ 0) (h : ‖d.L x‖ ≤ R) (a : d.Good 1 y)
    (hy : ‖y‖ = 1) : ‖d.L (x/y)‖ ≤ R :=
  div hR hx (nz hy) h ((a.log hy).trans hR)

/-- The p-adic distance from one of a fourth root is the norm
of an integer ratio times an integral unit with integral coefficient. -/
theorem near_four (d : Coefficients p) (hp : 5 ≤ p) (t : Triple) (hc : p ∣ t.c)
    (hR : 1 ≤ R) (hL : ‖d.L t.c‖ ≤ R)
    (he : r^4 = base t p) (hr : ‖r-1‖ < 1) :
    d.Good 1 r ∧ ‖d.L (r-1)‖ ≤ R := by
  have hb : ‖(t.b : PadicAlgCl p)‖ = 1 :=
    unit_nat fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Fact.out,h,hc⟩) t.cop_bc
  have a : d.Good 1 r := by
    apply of_log (near_unit hr).le
    apply fourth_root hp le_rfl (nz (near_unit hr))
    rw [he]
    apply Good.log (((d.nat t.a).neg hp le_rfl).div (d.nat _) hb le_rfl)
    exact near_unit (x:=base t p) (by rw [← he,fourth hp hr]; exact hr)
  have hu : ‖r+1‖ = 1 := perturb (unit_two hp) (by rwa [show r+1-2 = r-1 by ring])
  have hv : ‖r^2+1‖ = 1 := perturb (unit_two hp)
    (by rw [show r^2+1-2 = r^2-1 by ring,square hp hr]; exact hr)
  have g : d.Good 1 ((r+1)*(r^2+1)) :=
    (a.add (d.unit le_rfl) le_rfl).mul
      ((show d.Good 1 (r^2) by rw [sq]; exact a.mul a le_rfl).add
        (d.unit le_rfl) le_rfl) le_rfl
  have hgn : ‖(r+1)*(r^2+1)‖ = 1 := by rw [norm_mul,hu,hv,one_mul]
  have nh : (t.c : PadicAlgCl p) ≠ 0 := by exact_mod_cast t.hc.ne'
  have h₀ : ‖d.L (base t p-1)‖ ≤ R := by
    rw [base_sum,← neg_one_mul]
    exact cancel_unit hR (mul_ne_zero (by norm_num) nh)
      (mul hR (by norm_num) nh ((d.minus_one hp).trans hR)
        hL) (d.nat _) hb
  refine ⟨a,?_⟩
  have eq : r-1 = (base t p-1)/((r+1)*(r^2+1)) := by
    rw [← he,eq_div_iff (nz hgn)]
    ring
  rw [eq]
  exact cancel_unit hR (sub_ne_zero.mpr (base_regular t).2) h₀ g hgn

theorem inner_difference (hp : 5 ≤ p) (i : PadicAlgCl p) {j : PadicAlgCl p} (hj : j^2 = -1)
    (hr : ‖r-1‖ < 1) : twist i (j*r)-i*j = ((r-1)*(i*(j-1)))/(1-j*r) := by
  rw [twist,← mul_div_assoc,sub_eq_iff_eq_add,div_add' _ _ _ (nz (inner_units hp hj hr).1)]
  congr 1
  linear_combination i*r*hj

/-- Both signs of the inner branch follow from one formula.
Here j is i or -i and the cube of the limiting flag is i*j. -/
theorem inner_coeff (hR : 1 ≤ R) (hp : 5 ≤ p) (hi : i^2 = -1) {j : PadicAlgCl p} (hj : j^2 = -1)
    (hr : ‖r-1‖ < 1) (hne : r ≠ 1) (a : d.Good 1 r)
    (h : ‖d.L (r-1)‖ ≤ R) :
    ‖d.L (twist i (j*r) - i*j)‖ ≤ R := by
  have g := d.sign hp hj
  have hu := (inner_units hp hj hr).1
  have hunit : ‖i*(j-1)‖ = 1 := by
    rw [norm_mul,unit_i hi,one_mul,norm_sub_rev]
    simpa using (inner_units hp hj (r:=1) (by simp)).1
  rw [inner_difference hp i hj hr]
  exact cancel_unit hR (mul_ne_zero (sub_ne_zero.mpr hne) (nz hunit))
    (scale_by_unit hR (sub_ne_zero.mpr hne) h
      ((d.sign hp hi).mul (g.sub (d.unit le_rfl) hp le_rfl) le_rfl) hunit)
    ((d.unit le_rfl).sub (g.mul a le_rfl) hp le_rfl) hu

end Curvy.PrimeOrders.LocalX.Coefficients
end
