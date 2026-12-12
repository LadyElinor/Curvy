module

public import Curvy.RiemannBridge

/-! # Weighted forms on finite spectral windows of degree-one cohomology -/

@[expose] public section
namespace Curvy.Descent
open Geometry Complex
open scoped ComplexConjugate
noncomputable section

def evaluate (s : ℂ) : E →ₐ[ℂ] ℂ where
  toFun f := f.val s
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable {D : Levels}

def character (z : Spec D) : H₁ D →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ _ (evaluate z.val) (by
    intro f hf
    rw [image_eq D, ideal, Ideal.mem_span_singleton] at hf
    obtain ⟨g,rfl⟩ := hf
    change symbol z.val * g.val z.val = 0
    have he : symbol z.val = 0 := (spectrum _).mp (spectrumEquiv D z).property
    rw [he, zero_mul])

@[simp] theorem character_apply (z : Spec D) (f : E) :
    character z (descend D f) = f.val z.val := rfl

theorem length_pos (z : Spec D) : 0 < (lengthAt D z.val : ℝ) := by
  rw [multiplicity]
  exact ZeroTail.order_pos (toZero (spectrumEquiv D z))

def pairing (F : Finset (Spec D)) (x y : H₁ D) : ℂ :=
  ∑ z ∈ F, (lengthAt D z.val : ℂ) * conj (character z x) * character z y

def energy (F : Finset (Spec D)) (x : H₁ D) : ℝ :=
  ∑ z ∈ F, (lengthAt D z.val : ℝ) * ‖character z x‖^2

theorem pairing_self (F : Finset (Spec D)) (x : H₁ D) :
    pairing F x x = (energy F x : ℂ) := by
  simp only [pairing, energy, ofReal_sum, ofReal_mul, ofReal_natCast, ofReal_pow,
    mul_assoc, conj_mul']

theorem energy_nonneg (F : Finset (Spec D)) (x : H₁ D) : 0 ≤ energy F x :=
  Finset.sum_nonneg fun z _ => mul_nonneg (length_pos z).le (sq_nonneg _)

theorem energy_zero (F : Finset (Spec D)) (x : H₁ D) :
    energy F x = 0 ↔ ∀ z ∈ F, character z x = 0 := by
  rw [energy, Finset.sum_eq_zero_iff_of_nonneg
    (fun z _ => mul_nonneg (length_pos z).le (sq_nonneg _))]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro _
  rw [mul_eq_zero, or_iff_right (length_pos z).ne', sq_eq_zero_iff, norm_eq_zero]

theorem energy_preserved (h : RiemannHypothesis) (F : Finset (Spec D))
    (x : H₁ D) (t : ℝ) : energy F (evolution D t * x) = energy F x := by
  apply Finset.sum_congr rfl
  intro z _
  have hw : ‖character z (evolution D t)‖ = 1 :=
    (rh_iff_oscillatory D).mp h z t
  rw [map_mul, norm_mul, hw, one_mul]

theorem rh_iff_isometry (D : Levels) :
    RiemannHypothesis ↔ ∀ (F : Finset (Spec D)) (x : H₁ D) (t : ℝ),
      energy F (evolution D t * x) = energy F x := by
  refine ⟨fun h => energy_preserved h, fun h => (rh_iff_oscillatory D).mpr ?_⟩
  intro z t
  have he := h {z} 1 t
  simp only [energy, Finset.sum_singleton, mul_one, map_one, norm_one, one_pow] at he
  have hn : ‖character z (evolution D t)‖ ^ 2 = 1 :=
    mul_left_cancel₀ (length_pos z).ne' (he.trans (mul_one _).symm)
  change ‖character z (evolution D t)‖ = 1
  nlinarith [norm_nonneg (character z (evolution D t))]

end
end Curvy.Descent
