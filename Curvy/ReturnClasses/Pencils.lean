module

public import Curvy.ReturnClasses.Diagram
public import Curvy.ExteriorComplex

/-! # What passes through the exterior determinant construction?

Use the marked transfers in the existing forward and reflected pencils.
Separate determinants forget the marks. Pairing the two operator parts
before taking determinants retains them, at every Mellin parameter.
-/

@[expose] public section
namespace Curvy.ReturnClasses
open Geometry Descent Complex
noncomputable section

variable (p d : ℕ) [NeZero p]

def forward (u : ℕ) (s : ℂ) : Matrix (Raw p d) (Raw p d) ℂ :=
  1 - weight p s • (marked p d u).map ofReal

def reverse (v : ℕ) (s : ℂ) := (forward p d v (1-s)).transpose

theorem zero_marks (s : ℂ) :
    forward p d 0 s = pencil p (d+1) s ∧ reverse p d 0 s = dual p (d+1) s := by
  simp only [forward,reverse,unmarked,pencil,dual,and_self]

theorem forward_det (u : ℕ) (s : ℂ) :
    (forward p d u s).det = (pencil p (d+1) s).det := by
  obtain ⟨e,h⟩ := conjugate p d u
  have h1 := h 1
  simp only [pow_one] at h1
  rw [← Matrix.det_submatrix_equiv_self e (forward p d u s)]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply,forward,pencil,Matrix.sub_apply,Matrix.one_apply,
    e.injective.eq_iff,Matrix.smul_apply,Matrix.map_apply,h1]

theorem reverse_det (v : ℕ) (s : ℂ) :
    (reverse p d v s).det = (dual p (d+1) s).det := by
  rw [reverse,dual,Matrix.det_transpose,Matrix.det_transpose,forward_det]

theorem weights_cancel (s : ℂ) : weight p s * weight p (1-s) = 1 := by
  have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [weight,weight,← cpow_add _ _ hn,show (1:ℂ)/2-s+(1/2-(1-s)) = 0 by ring,cpow_zero]

def mixed (u v : ℕ) (s : ℂ) :=
  ((1 - forward p d u s) * (1 - reverse p d v s)).trace

theorem mixed_eq (u v : ℕ) (s : ℂ) :
    mixed p d u v s = (pairing p d u v : ℂ) := by
  rw [mixed,reverse,forward,forward,Matrix.transpose_sub,Matrix.transpose_one,
    sub_sub_cancel,sub_sub_cancel,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,weights_cancel,one_smul]
  change ((marked p d u).map (⇑ofRealHom) *
    (marked p d v).transpose.map (⇑ofRealHom)).trace = _
  rw [← Matrix.map_mul]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.map_apply,pairing,ofReal_sum]
  rfl

/-- A concrete failure to factor through the two entire determinant functions. -/
theorem no_recovery (h : 1 < p^d) (s : ℂ) :
    ¬ ∃ f : (ℂ → ℂ) → (ℂ → ℂ) → ℂ, ∀ u v : ℕ,
      f (fun w => (forward p d u w).det) (fun w => (reverse p d v w).det) =
        mixed p d u v s := by
  rintro ⟨f,hf⟩
  have ha := hf 0 0
  have hb := hf 0 1
  have hn : ¬ 0 ≡ 1 [MOD p^d] := fun e =>
    h.not_ge (Nat.le_of_dvd (by decide) (Nat.modEq_zero_iff_dvd.mp e.symm))
  simp only [forward_det,reverse_det,mixed_eq,pairing_eq,ite_eq_left (Nat.ModEq.refl 0),
    ite_eq_right hn,ofReal_zero,ofReal_pow,ofReal_natCast] at ha hb
  exact pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne p) : (p : ℂ) ≠ 0) (ha.symm.trans hb)

/-- For an arbitrary finite family, this product is the single tensor trace. -/
theorem mixed_product {I : Type} [Fintype I] [DecidableEq I] (F : Family I)
    (u v : I → ℕ) (s : ℂ) :
    (∏ i, mixed (F.p i) (F.depth i) (u i) (v i) s) = (F.readout u v : ℂ) := by
  simp only [mixed_eq,Family.factor,ofReal_prod]

/-- A single product of the marked forward and reverse operator pairings
tests all four relations at any common value of the Mellin parameter. -/
theorem mixed_gluing {q : Companions.Chain} {m : Companions.Profile} {x y z : ℕ}
    (h : q.realizes m x y z) (s : ℂ) :
    (∏ i, mixed ((diagram q).p i) ((diagram q).depth i)
      (incoming q x y i) (outgoing q y z i) s) ≠ 0 ↔ q.reuses x y z := by
  rw [mixed_product,ofReal_ne_zero]
  exact joint_iff h

/-- The actual exterior section equations are unchanged for arbitrary
markings, even when the two directions are marked independently. -/
theorem exterior (D U V : Levels) (a b : Geometry.E) :
    (a,b) ∈ sections (fun r => D r + 1) ↔
    (∀ s : ℂ, 1 < s.re → b.val s = a.val s * (gaussian s * ∏' r : Nat.Primes,
      let _ : NeZero r.val := ⟨r.property.ne_zero⟩
      (forward r.val (D r) (U r) s).det⁻¹)) ∧
    (∀ s : ℂ, s.re < 0 → b.val s = a.val s * (gaussian (1-s) * ∏' r : Nat.Primes,
      let _ : NeZero r.val := ⟨r.property.ne_zero⟩
      (reverse r.val (D r) (V r) s).det⁻¹)) := by
  change Right (fun r => D r + 1) a b ∧ Left (fun r => D r + 1) a b ↔ _
  simp only [Right,Left,rightValue,leftValue,forwardFactor,reverseFactor,forward_det,reverse_det]

end
end Curvy.ReturnClasses
