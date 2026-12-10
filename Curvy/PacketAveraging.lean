module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Rat.Cast.Order

/-! # The finite transverse average of orbit labels
The averaging matrix projects onto the functions constant across a finite quotient
of a packet-label space. All statements here concern this finite label factor.
-/

@[expose] public section

namespace Curvy.Packet

variable (Q : Type*) [Fintype Q]

/-- Equal-weight averaging over the packet labels. -/
def average : Matrix Q Q ℚ := fun _ _ ↦ (Fintype.card Q : ℚ)⁻¹

theorem average_mulVec (f : Q → ℚ) (i : Q) :
    (average Q).mulVec f i = (Fintype.card Q : ℚ)⁻¹ * ∑ j, f j := by
  simp only [Matrix.mulVec, dotProduct, average, Finset.mul_sum]

theorem trace_average_diagonal [DecidableEq Q] (f : Q → ℚ) :
    (average Q * Matrix.diagonal f).trace = (Fintype.card Q : ℚ)⁻¹ * ∑ i, f i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, average, Finset.mul_sum]

variable [Nonempty Q]

theorem average_idempotent : average Q * average Q = average Q := by
  have hN : (Fintype.card Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i j
  simp [Matrix.mul_apply, average, nsmul_eq_mul, hN]

theorem trace_average : (average Q).trace = 1 := by
  have hN : (Fintype.card Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [Matrix.trace, Matrix.diag, average, nsmul_eq_mul, hN]

theorem trace_complement [DecidableEq Q] :
    ((1 : Matrix Q Q ℚ) - average Q).trace = Fintype.card Q - 1 := by
  rw [Matrix.trace_sub, Matrix.trace_one, trace_average]

/-- Equal-size refinement preserves the mean of every observable from the coarser level. -/
theorem mean_refines (Q R : Type*) [Fintype Q] [Fintype R] [Nonempty R] (f : Q → ℚ) :
    (Fintype.card (Q × R) : ℚ)⁻¹ * (∑ qr : Q × R, f qr.1) =
      (Fintype.card Q : ℚ)⁻¹ * ∑ i, f i := by
  have hr : (Fintype.card R : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  rw [mul_inv_rev]
  calc
    _ = (Fintype.card Q : ℚ)⁻¹ * (((Fintype.card R : ℚ)⁻¹ * (Fintype.card R : ℚ)) *
      ∑ i, f i) := by ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ hr, one_mul]

end Curvy.Packet
