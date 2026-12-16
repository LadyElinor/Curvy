module

public import Curvy.PrimeWindow.Test

/-! # Localizing a Taylor coefficient to one long window

For a center of real part a, choose k close to 6aU/5. Two exponential
tilts control the tails of the moment outside [U,3U/2]. The constants
are deliberately loose. No asymptotic factorial estimate is required.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Real
noncomputable section

def index (a U : ℝ) := ⌈6*a*U/5⌉₊

variable {a U t θ β : ℝ}

theorem indices (ha : 1000 ≤ a) (hU : 1 ≤ U) :
    U ≤ (index a U : ℝ) ∧ 6*a*U/5 ≤ (index a U : ℝ) ∧
    (index a U : ℝ) ≤ 5*a*U/4 := by
  have hl := Nat.le_ceil (6*a*U/5)
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ 6*a*U/5)
  unfold index
  have h := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ U)
  exact ⟨by linarith, hl, by linarith⟩

private theorem tilt {D B s : ℝ} (k : ℕ) (ht : 0 ≤ t) (hD : 0 < D) (hB : 0 < B)
    (h : s + B*t ≤ k * log (B/D)) :
    (t^k / k.factorial) * exp s ≤ D⁻¹ ^ k := by
  apply le_of_mul_le_mul_left _ (pow_pos hB k)
  rw [← mul_assoc, ← mul_div_assoc, ← mul_pow, ← mul_pow, ← div_eq_mul_inv,
    ← exp_log (show 0 < B/D by positivity), ← exp_nat_mul]
  exact (mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp _ (by positivity) k)
    (exp_pos _).le).trans (by rw [← exp_add]; exact exp_le_exp.mpr (by linarith))

theorem outside (ha : 1000 ≤ a) (hU : 1 ≤ U) (ht : 0 ≤ t)
    (hb : 0 < β) (hb1 : β < 1) (ho : t < U ∨ 3*U/2 < t) :
    (t ^ index a U / (index a U).factorial) * exp ((4-a)*t) ≤ (a-β)⁻¹ ^ index a U := by
  have hp : 0 < a := by linarith
  have hD : 0 < a-β := by linarith
  obtain ⟨_,hl,hu⟩ := indices ha hU
  have haU := mul_le_mul_of_nonneg_right ha (show 0 ≤ U by linarith)
  rcases ho with h|h
  · apply tilt _ ht hD (show 0 < 11*a/10 by positivity)
    have he : 1/11 ≤ log (11*a/10 / (a-β)) := by
      refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
      rw [inv_div]
      field_simp
      linarith
    have h1 := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (index a U))
    have h2 := mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ 4+a/10)
    linarith
  · apply tilt _ ht hD (show 0 < 9*a/10 by positivity)
    have he : -(1/9) ≤ log (9*a/10 / (a-β)) := by
      refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
      rw [inv_div]
      field_simp
      linarith
    have h1 := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (index a U))
    have h2 := mul_le_mul_of_nonneg_left h.le (show 0 ≤ a/10-4 by linarith)
    linarith

/-- The envelope used to integrate both the real and the oscillating moment. -/
theorem localized {g : ℝ → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (growth : ∀ t ≥ 0, |g t| ≤ C * exp (3*t))
    (ha : 1000 ≤ a) (hU : 1 ≤ U) (ht : 0 ≤ t) (hθ : 0 < θ)
    (hgap : θ < β) (hb : β < 1)
    (hw : ∀ u ∈ Set.Icc U (3*U/2), g u ≤ exp (θ*u)) :
    g t * (t ^ index a U / (index a U).factorial) * exp (-a*t) ≤
      C * (a-β)⁻¹ ^ index a U * exp (-(β-θ)*t) := by
  have hD : 0 < a-β := by linarith
  let k := index a U
  by_cases hi : t ∈ Set.Icc U (3*U/2)
  · have h := tilt k ht hD hD (s := -(a-β)*t) (by rw [div_self hD.ne', log_one]; ring_nf; exact le_rfl)
    have h' := mul_le_mul_of_nonneg_right h (exp_pos (-(β-θ)*t)).le
    have he := le_mul_of_one_le_left (show 0 ≤ (a-β)⁻¹ ^ k by positivity) hC
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw t hi)
      (by positivity : 0 ≤ t^k / (k.factorial : ℝ))) (exp_pos _).le).trans ?_
    refine le_trans ?_ (h'.trans (mul_le_mul_of_nonneg_right he (exp_pos _).le))
    rw [mul_comm (exp _),mul_assoc,← exp_add,mul_assoc,← exp_add]
    exact le_of_eq (by congr 2; ring)
  · have ho : t < U ∨ 3*U/2 < t := by
      by_cases h : t < U
      · exact .inl h
      · exact .inr (lt_of_not_ge fun ht' => hi ⟨not_lt.mp h,ht'⟩)
    have h := outside ha hU ht (hθ.trans hgap) hb ho
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (growth t ht)) (by positivity : 0 ≤ t^k / (k.factorial : ℝ)))
      (exp_pos _).le).trans ?_
    have h' := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ C)
    have ht' : exp (-t) ≤ exp (-(β-θ)*t) := exp_le_exp.mpr (by nlinarith)
    refine le_trans ?_ (mul_le_mul h' ht' (exp_pos _).le (by positivity))
    rw [mul_assoc C, mul_comm (exp _), mul_assoc C, mul_assoc, ← exp_add, mul_assoc C,
      mul_assoc, ← exp_add]
    exact le_of_eq (by congr 3; ring)

end
end Curvy.PrimeWindow
