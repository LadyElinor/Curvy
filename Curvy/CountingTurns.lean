module

public import Curvy.CountingEuler
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-! # Counting the half-turns on a horizontal zeta edge

Use a primitive of ζ'/ζ, so the angle is continuous even through a cut
of the principal logarithm. Each successive half-turn forces a distinct
zero of the analytic continuation of the normalized real part.
-/

@[expose] public section
namespace Curvy.Counting
open Filter Topology Set MeasureTheory Complex Contour
open scoped Real ComplexConjugate
noncomputable section

def ratio (y : ℝ) (z : ℂ) := riemannZeta (z+y*I) / riemannZeta (line (3/2) y)
def paired (y : ℝ) (z : ℂ) := (ratio y z + ratio (-y) z)/2
def changeLog (y x : ℝ) := across (logDeriv riemannZeta) (3/2) x y
def angle (y x : ℝ) := |(changeLog y x).im|

theorem ratio_center (y : ℝ) : ratio y (3/2) = 1 := by
  have hn := riemannZeta_ne_zero_of_one_lt_re (by norm_num : 1 < (line (3/2) y).re)
  simp only [ratio, ← show line (3/2) y = (3:ℂ)/2 + y*I by simp [line], div_self hn]

theorem paired_center (y : ℝ) : paired y (3/2) = 1 := by
  rw [paired,ratio_center,ratio_center]; norm_num

theorem paired_real (x y : ℝ) : paired y x = ((ratio y x).re : ℂ) := by
  have h : ratio (-y) x = conj (ratio y x) := by
    simp only [ratio, map_div₀, ← riemannZeta_conj]
    simp [line, map_ofNat]
  rw [paired,h,add_conj]
  push_cast
  ring

variable {T y : ℝ}

private theorem edge_regular (ht : 0 < T) (ho : offOrdinate T) (hy : |y| = T)
    {x : ℝ} (hx : 0 < x) :
    line x y ≠ 1 ∧ riemannZeta (line x y) ≠ 0 := by
  have h : (line x y).im ≠ 0 := by rw [line_im]; exact abs_pos.mp (hy.symm ▸ ht)
  exact ⟨fun e => by simp [e] at h, zeta_ne ho hy (by simpa) (line_im ..)⟩

theorem change_deriv (ht : 0 < T) (ho : offOrdinate T) (hy : |y| = T)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (changeLog y) (logDeriv riemannZeta (line x y)) x := by
  let f := fun t => logDeriv riemannZeta (line t y)
  have hc : ∀ t ∈ Ioi (0:ℝ), ContinuousAt f t := by
    intro t h
    obtain ⟨hn,hz⟩ := edge_regular ht ho hy h
    exact (zeta_diff hn hz).continuousAt.comp (f := fun u => line u y)
      (show Continuous (fun u => line u y) by unfold line; fun_prop).continuousAt
  have hi : IntervalIntegrable f volume (3/2) x := by
    apply ContinuousOn.intervalIntegrable
    intro t h
    exact (hc t (lt_of_lt_of_le (lt_min (by norm_num) hx) h.1)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hc x hx) (hc x hx)

theorem change_exp (ht : 0 < T) (ho : offOrdinate T) (hy : |y| = T)
    {x : ℝ} (hx : 0 < x) : ratio y x = exp (changeLog y x) := by
  let G := fun t => riemannZeta (line t y) * exp (-changeLog y t)
  have hd : ∀ t ∈ uIcc (3/2:ℝ) x, HasDerivAt G 0 t := by
    intro t h
    have hp : 0 < t := lt_of_lt_of_le (lt_min (by norm_num) hx) h.1
    obtain ⟨hn,hz⟩ := edge_regular ht ho hy hp
    have hr := ((differentiableAt_riemannZeta hn).hasDerivAt.comp (t:ℂ)
      ((hasDerivAt_id' (t:ℂ)).add_const ((y:ℂ)*I))).comp_ofReal
    have hg := hr.mul (change_deriv ht ho hy hp).neg.cexp
    convert hg using 1
    · rfl
    change 0 = deriv riemannZeta (line t y) * 1 * exp (-changeLog y t) +
      riemannZeta (line t y) * (exp (-changeLog y t) * -logDeriv riemannZeta (line t y))
    rw [logDeriv_apply]
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_const)
  have he : G x = G (3/2) := sub_eq_zero.mp (by simpa using h.symm)
  have hc : changeLog y (3/2) = 0 := by simp [changeLog, across]
  simp only [G, hc,exp_zero,inv_one,mul_one,exp_neg] at he
  have hn := riemannZeta_ne_zero_of_one_lt_re (by norm_num : 1 < (line (3/2) y).re)
  change riemannZeta (line x y) / riemannZeta (line (3/2) y) = _
  rw [div_eq_iff hn, mul_comm]
  exact (div_eq_iff (exp_ne_zero _)).mp (by rw [div_eq_mul_inv]; exact he)

theorem crossing (ht : 0 < T) (ho : offOrdinate T) (hy : |y| = T)
    {k : ℕ} (hk : k < ⌊|(turn y).im| / π⌋₊) :
    ∃ x ∈ Icc (1/2:ℝ) (3/2), angle y x = k*π + π/2 ∧ paired y x = 0 := by
  have hc : ContinuousOn (angle y) (Icc (1/2) (3/2)) := by
    intro x hx
    exact (continuous_im.continuousAt.comp
      (change_deriv ht ho hy (by linarith [hx.1] : 0 < x)).continuousAt).abs.continuousWithinAt
  have ha : angle y (3/2) = 0 := by simp [angle,changeLog,across]
  have hb : angle y (1/2) = |(turn y).im| := by
    rw [angle,changeLog,turn,across,across,intervalIntegral.integral_symm,neg_im,abs_neg]
  have hl : (k:ℝ)+1 ≤ |(turn y).im|/π :=
    (by exact_mod_cast hk : (k:ℝ)+1 ≤ (⌊|(turn y).im|/π⌋₊:ℝ)).trans
      (Nat.floor_le (by positivity))
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (by norm_num : (1/2:ℝ) ≤ 3/2) hc
    (show (k:ℝ)*π + π/2 ∈ Icc (angle y (3/2)) (angle y (1/2)) by
      rw [ha,hb]; exact ⟨by positivity, by linarith [(le_div_iff₀ Real.pi_pos).mp hl,Real.pi_pos]⟩)
  refine ⟨x,hx,he,?_⟩
  have e : Real.cos (changeLog y x).im = 0 := by
    rw [← Real.cos_abs, ← angle, he, Real.cos_add_pi_div_two,Real.sin_nat_mul_pi,neg_zero]
  rw [paired_real,change_exp ht ho hy (by linarith [hx.1] : 0 < x),exp_re,e,mul_zero,ofReal_zero]

end
end Curvy.Counting
