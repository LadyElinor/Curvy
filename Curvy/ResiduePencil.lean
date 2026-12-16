module

public import Curvy.ResidueTransfer
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Dual residue differentials and their determinants -/

@[expose] public section
namespace Curvy.Descent
open Complex Geometry
noncomputable section

variable (p : ℕ) [NeZero p] (d : ℕ)

/-- The local cochain differential with the centered Mellin parameter. -/
def weight (s : ℂ) : ℂ := (p : ℂ) ^ (1/2 - s)

def pencil (s : ℂ) :=
  (1 : Matrix (Cell p d) (Cell p d) ℂ) - weight p s • (transfer p d).map ofReal

/-- The opposite time direction acts on the linear dual. -/
def dual (s : ℂ) := (pencil p d (1-s)).transpose

theorem pencil_apply (s : ℂ) (i j : Cell p d) :
    pencil p d s i j = (if i = j then 1 else 0) -
      (if (p : Cell p d) * i = j then (p : ℂ)^(-s) else 0) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hr : (Fintype.card (Cell p d) : ℝ) / Fintype.card (Cell p (d+1)) = (p : ℝ)⁻¹ := by
    simp only [Cell, ZMod.card, Nat.cast_pow, Nat.cast_mul, pow_succ]
    field_simp
  have hw : weight p s * (↑(Real.sqrt ((p : ℝ)⁻¹)) : ℂ) = (p : ℂ)^(-s) := by
    have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    rw [weight, Real.sqrt_inv, ofReal_inv, Real.sqrt_eq_rpow, ofReal_cpow hp.le]
    push_cast
    rw [← cpow_neg, ← cpow_add _ _ hn]
    ring_nf
  simp only [pencil, transfer, hr, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.map_apply, pull, Matrix.of_apply, smul_eq_mul]
  rw [Real.sqrt_inv, ofReal_inv] at hw
  split_ifs <;> simp [hw]

omit [NeZero p] in
/-- A permutation using only diagonal and dilation entries is the identity. -/
theorem only_diagonal (σ : Equiv.Perm (Cell p d))
    (h : ∀ i, σ i = i ∨ (p : Cell p d) * σ i = i) : σ = 1 := by
  have hf (i : Cell p d) (hi : σ i ≠ i) (k : ℕ) :
      ∃ j : Cell p d, (p : Cell p d)^k * j = i := by
    induction k generalizing i with
    | zero => exact ⟨i, by simp⟩
    | succ k ih =>
      obtain ⟨j,hj⟩ := ih (σ i) (fun e => hi (σ.injective e))
      exact ⟨j, by rw [pow_succ', mul_assoc, hj, (h i).resolve_left hi]⟩
  have hz : (p : Cell p d)^d = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have moved (i : Cell p d) (hi : σ i ≠ i) : i = 0 := by
    obtain ⟨j,hj⟩ := hf i hi d
    rw [hz, zero_mul] at hj
    exact hj.symm
  ext i
  by_contra hn
  exact hn ((moved (σ i) (fun e => hn (σ.injective e))).trans (moved i hn).symm)

theorem det_pencil (s : ℂ) : (pencil p d s).det = 1 - (p : ℂ)^(-s) := by
  rw [Matrix.det_apply', Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
    rw [Finset.prod_eq_single_of_mem 0 (Finset.mem_univ _)]
    · simp [pencil_apply]
    · intro i _ hi
      have hn : (p : Cell p d) * i ≠ i := by simpa using (mt (fixed_cell p d 0 i).mp hi)
      simp [pencil_apply, hn]
  · intro σ _ hn
    have h : ¬∀ i, σ i = i ∨ (p : Cell p d) * σ i = i :=
      fun he => hn (only_diagonal p d σ he)
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pencil_apply, hi, he]), mul_zero]

theorem det_dual (s : ℂ) : (dual p d s).det = 1 - (p : ℂ)^(-(1-s)) := by
  rw [dual, Matrix.det_transpose, det_pencil]

theorem pencil_square {e : ℕ} (h : d ≤ e) (s : ℂ) :
    pencil p e s * (inflate p d h).map ofReal =
    (inflate p d h).map ofReal * pencil p d s := by
  have hf := congrArg (fun A => Matrix.map A (⇑ofRealHom)) (forward_square p d h)
  simp only [Matrix.map_mul] at hf
  unfold pencil
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul]
  exact congrArg (fun A => (inflate p d h).map ofReal - weight p s • A) hf

theorem dual_square {e : ℕ} (h : d ≤ e) (s : ℂ) :
    ((inflate p d h).map ofReal).transpose * dual p e s =
    dual p d s * ((inflate p d h).map ofReal).transpose := by
  simpa only [dual, Matrix.transpose_mul] using
    congrArg Matrix.transpose (pencil_square p d h (1-s))

end
end Curvy.Descent
