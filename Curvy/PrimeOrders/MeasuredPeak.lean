module

public import Curvy.PrimeOrders.RealReadings
public import Curvy.PrimeOrders.ExactFlag

/-! # The exact isolated envelope on both measured branches

For the selected flag the ordinary floor is attained when p does not
divide the contact order. In the divisible case the two axis terms
already dominate the coefficient.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Periods

open Coefficients ThreeSites
variable {p : ℕ} [Fact p.Prime]

theorem radius_sq (s : ℂ_[p]) {r : ℝ} (hr : 0 < r) : ‖s‖ ≤ radius s r ^ 2 := by
  rw [sq,← div_mul_cancel₀ ‖s‖ hr.ne'] -- put the two factors on the same scale
  exact mul_le_mul (le_max_right _ _) (le_max_left _ _) hr.le (radius_pos s hr).le

theorem measured_profile (hp : 5 ≤ p) (t : Triple)
    {i j r u ζ : PadicAlgCl p}
    (hm : 3 ≤ t.c.factorization p) (hi : i^2 = -1) (hj : j^2 = -1)
    (hr : r^4 = LocalX.base t p) (ha : ‖r-1‖ < 1) (hu : u ∈ points i (j*r))
    (hz : ζ^2+ζ+1 = 0) :
    let m := t.c.factorization p
    let e := if p ∣ m then m else m-1
    ∃ v : PadicAlgCl p, v^3 = i*j ∧ primitive ζ v ∧
      ∀ y : PadicAlgCl p, (coeffs p).Good 1 y → ‖y‖ = 1 →
        ∀ z : ℝ, profile ((det ζ v u/y : PadicAlgCl p) : ℂ_[p]) z =
          size p (Frequencies.two z m e) := by
  obtain ⟨gu,_,v,hv,hv',hd,h⟩ := (coeffs p).measured_flag hp t hm hi hj hr ha hu hz
  refine ⟨v,hv,hv',?_⟩
  intro y gy hy z
  obtain ⟨hc,he⟩ := h y gy hy
  let s := det ζ v u/y
  let m := t.c.factorization p
  have hs : ‖(s : ℂ_[p])‖ = size p m := by
    rw [size_nat,PadicComplex.norm_extends];exact hc
  rw [← two_size]
  change peak (s:ℂ_[p]) (size p (z/2)) = _
  rw [← hs,peak]
  by_cases hpm : p ∣ t.c.factorization p
  · rw [ite_eq_left hpm] at he ⊢
    have hb : ‖D (s : ℂ_[p])‖ ≤ ‖(s:ℂ_[p])‖ := by
      rw [PadicComplex.norm_extends];exact he.trans hc.ge
    have hl := radius_sq (s:ℂ_[p]) (show 0 < size p (z/2) from Real.exp_pos _)
    rw [max_eq_left (hb.trans hl),← hs]
    exact (max_eq_left hl).symm
  · rw [ite_eq_right hpm,size_nat]
    have ht := ((Fact.out : p.Prime).dvd_iff_one_le_factorization t.hc.ne').mpr
      (show 1 ≤ t.c.factorization p by omega)
    have hL := (coeffs p).leading_chart hp t ht hpm hi hj hr ha hu hz gu hv hd gy hy
    have eq : ‖D (s:ℂ_[p])‖ = distance p (t.c.factorization p-1) := by
      change ‖(coeffs p).D (det ζ v u/y)‖ = _
      rw [norm_D,hL.2,hc,mul_comm,times_p (by omega)]
    rw [eq]
    rfl

/-- In particular the unscaled determinant chart uses the denominator 1. -/
theorem measured_supremum (hp : 5 ≤ p) (t : Triple)
    {i j r u ζ : PadicAlgCl p}
    (hm : 3 ≤ t.c.factorization p) (hi : i^2 = -1) (hj : j^2 = -1)
    (hr : r^4 = LocalX.base t p) (ha : ‖r-1‖ < 1) (hu : u ∈ points i (j*r))
    (hz : ζ^2+ζ+1 = 0) :
    let m := t.c.factorization p
    let e := if p ∣ m then m else m-1
    ∃ v : PadicAlgCl p, v^3 = i*j ∧ primitive ζ v ∧ ∀ z : ℝ,
      IsLUB (products (det ζ v u : ℂ_[p]) (size p (z/2))) (size p (Frequencies.two z m e)) := by
  obtain ⟨v,hv,hv',h⟩ := measured_profile hp t hm hi hj hr ha hu hz
  refine ⟨v,hv,hv',fun z => ?_⟩
  have e := h 1 ((coeffs p).unit le_rfl) norm_one z
  rw [div_one] at e
  rw [← e]
  exact real_peak _ (Real.exp_pos _)

end Curvy.PrimeOrders.LocalX.Periods
end
