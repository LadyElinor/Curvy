module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

public section

namespace Curvy

/-- In a one-channel loop the primitive and twice-repeated orbit weights,
divided by the primitive length, are 2 Re(a) and 2 Re(a²). A contraction
cannot match the centered zeta weights at log 2 and log 4 simultaneously.
This is the coefficient obstruction; the graph trace formula is external. -/
theorem scattering_atom_obstruction (a : ℂ) (ha : Complex.normSq a ≤ 1)
    (h₂ : 2 * a.re = -Real.sqrt 2) : 2 * (a ^ 2).re ≠ -1 := by
  intro h₄
  rw [pow_two, Complex.mul_re] at h₄
  rw [Complex.normSq_apply] at ha
  have hsq : (2 * a.re) ^ 2 = (Real.sqrt 2) ^ 2 := by rw [h₂, neg_sq]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end Curvy
