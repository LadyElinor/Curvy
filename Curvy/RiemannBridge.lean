module

public import Curvy.ExteriorControl

/-! # The interface with Mathlib's RiemannHypothesis

No external theorem is assumed in the equivalences. All implications
using RH explicitly take the standard proposition as a hypothesis.
-/

@[expose] public section
namespace Curvy.Descent
open Geometry Complex
noncomputable section

theorem rh_iff_spectrum (D : Levels) :
    RiemannHypothesis ↔ ∀ z : Spec D, z.val.re = 1/2 := by
  constructor
  · intro h z
    obtain ⟨hz,hpos,hlt⟩ := (spec_iff D _).mp z.property
    apply h _ hz
    · rintro ⟨n,hn⟩
      rw [hn] at hpos
      simp at hpos
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · intro e
      simp [e] at hlt
  · intro h s hz ht h1
    have h0 : s ≠ 0 := by
      intro e
      rw [e,riemannZeta_zero] at hz
      norm_num at hz
    have hn : Gammaℝ s ≠ 0 := by
      intro he
      obtain ⟨n,hn⟩ := Gammaℝ_eq_zero_iff.mp he
      cases n with
      | zero => exact h0 (by simpa using hn)
      | succ n => exact ht ⟨n,by simpa [neg_mul] using hn⟩
    have hc : completedRiemannZeta s = 0 :=
      (div_eq_zero_iff.mp ((riemannZeta_def_of_ne_zero h0).symm.trans hz)).resolve_right hn
    have hp : 0 < s.re := by
      by_contra! hle
      have hu : 1 ≤ (1-s).re := by simp [hle]
      apply riemannZeta_ne_zero_of_one_le_re hu
      rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr (Ne.symm h1)),
        completedRiemannZeta_one_sub, hc, zero_div]
    exact h ⟨s,(spec_iff D s).mpr ⟨hz,hp,lt_of_not_ge
      (fun ge => riemannZeta_ne_zero_of_one_le_re ge hz)⟩⟩

variable (D : Levels)

def oscillatory (s : ℂ) : Prop := ∀ t : ℝ, ‖(exponent t).val s‖ = 1

theorem oscillatory_iff (s : ℂ) : oscillatory s ↔ s.re = 1/2 := by
  have hn (t : ℝ) : ‖(exponent t).val s‖ = Real.exp ((s.re-1/2)*t) := by
    change ‖exp ((s-1/2)*t)‖ = _
    simp [norm_exp]
  constructor
  · intro h
    have he := h 1
    rwa [hn, mul_one, Real.exp_eq_one_iff, sub_eq_zero] at he
  · intro h t
    rw [hn, h, sub_self, zero_mul, Real.exp_zero]

theorem rh_iff_oscillatory :
    RiemannHypothesis ↔ ∀ z : Spec D, oscillatory z.val := by
  simp only [oscillatory_iff, rh_iff_spectrum D]

theorem real_parameters (h : RiemannHypothesis) (z : Spec D) :
    ((z.val - 1/2) / I).im = 0 := by
  simp [div_I, (rh_iff_spectrum D).mp h z]

/-- The symmetric deformation fails the oscillation test regardless of RH. -/
theorem twisted_growth :
    ∃ s : ℂ, ¬ IsUnit (Ideal.Quotient.mk (Ideal.span ({twist * relation} : Set E)) (shift s))
      ∧ ∀ t : ℝ, 0 < t → 1 < ‖(exponent t).val s‖ := by
  refine ⟨2, (extra_point (fun _ => 0)).2, ?_⟩
  intro t ht
  change 1 < ‖exp (((2 : ℂ)-1/2)*t)‖
  rw [norm_exp, Real.one_lt_exp_iff]
  simp
  linarith

end
end Curvy.Descent
