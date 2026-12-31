module

public import Curvy.GuinandWeil

/-! # Finite-height certificates for the four Guinand–Weil test windows -/

@[expose] public section
namespace Curvy.Contour

open Complex Set ZeroTail
open scoped Real ContDiff
noncomputable section

/-- Subtract the two exact corrections after truncating only the zero family. -/
def windowResidual (g : ℝ → ℝ) (R : ℝ) : ℂ :=
  (∑ z ∈ below R, term (liftTest g) z) - realPlace (liftTest g) - poleSum (liftTest g)

def windowError (g : ℝ → ℝ) (R : ℝ) : ℝ :=
  8 * JensenCount.tailRate R * StripDecay.constant (liftTest g) 3 / R ^ 2

variable {g : ℝ → ℝ} {R : ℝ}

theorem window_transfer (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hr : 1 ≤ R) {c : ℂ} (h : residual g = c) :
    ‖windowResidual g R - c‖ ≤ windowError g R := by
  rw [← h, norm_sub_rev, windowResidual, residual, sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right]
  exact JensenCount.log_tail (lift_smooth hg) (lift_compact hc) hr

/-- Neither a zero-free boundary nor an integer cutoff is required. -/
theorem finite_windows (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : Function.Even g) (hr : 1 ≤ R) :
    let S := Ioi 0 ∩ Function.support g
    let W := windowResidual g R
    let E := windowError g R
    (S ⊆ Iio (Real.log 2) → ‖W - 0‖ ≤ E) ∧
    (S ⊆ Ioo 0 (Real.log 3) → ‖W - ↑(-Real.sqrt 2 * Real.log 2 * g (Real.log 2))‖ ≤ E) ∧
    (S ⊆ Ioo (Real.log 3) (Real.log 5) → ‖W - ↑(-Real.log 2 * g (Real.log 4))‖ ≤ E) ∧
    (S ⊆ Ioo (Real.log 5) (Real.log 7) → ‖W - 0‖ ≤ E) := by
  obtain ⟨h₀, h₂, h₄, h₆⟩ := spectral_windows hg hc he
  exact ⟨fun hs => window_transfer hg hc hr (h₀ hs),
    fun hs => window_transfer hg hc hr (h₂ hs),
    fun hs => window_transfer hg hc hr (h₄ hs),
    fun hs => window_transfer hg hc hr (h₆ hs)⟩

end
end Curvy.Contour
