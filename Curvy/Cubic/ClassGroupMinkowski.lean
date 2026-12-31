module

public import Curvy.Cubic.ClassGroupReduction
public import Mathlib.NumberTheory.NumberField.ClassNumber

/-! # Minkowski reduction of the class-number-three target

This specializes Mathlib's actual ideal representative theorem to a totally
real quadratic field of discriminant 229. It separates the remaining
small-ideal and integral-basis obligations from the cardinality argument.
-/

@[expose] public section
namespace Curvy.CubicClassGroup
open scoped nonZeroDivisors
open NumberField NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K]

theorem small_ideal_representative
    (hrank : Module.finrank ℚ K = 2) (hreal : nrComplexPlaces K = 0)
    (hdisc : discr K = 229) (C : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = C ∧
      Ideal.absNorm (J : Ideal (𝓞 K)) ≤ 7 := by
  obtain ⟨J,hJ,hbound⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  refine ⟨J,hJ,?_⟩
  have hs : Real.sqrt (229 : ℝ) < 16 := by
    have hsq := Real.sq_sqrt (by norm_num : 0 ≤ (229 : ℝ))
    by_contra! h
    have hm : 0 ≤ (Real.sqrt (229 : ℝ)-16)*(Real.sqrt (229 : ℝ)+16) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  rw [hrank,hreal,hdisc] at hbound
  norm_num at hbound
  have hlt : (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) < 8 := by linarith
  have hnat : Ideal.absNorm (J : Ideal (𝓞 K)) < 8 := by exact_mod_cast hlt
  omega

theorem class_number_of_small_ideals
    (hrank : Module.finrank ℚ K = 2) (hreal : nrComplexPlaces K = 0)
    (hdisc : discr K = 229)
    (I : Ideal (𝓞 K)) (hI : I ≠ 0) (hc : (I^3).IsPrincipal) (hn : ¬ I.IsPrincipal)
    (hsmall : ∀ J : (Ideal (𝓞 K))⁰, Ideal.absNorm (J : Ideal (𝓞 K)) ≤ 7 →
      ClassGroup.mk0 J = 1 ∨ ClassGroup.mk0 J = idealClass I hI ∨
      ClassGroup.mk0 J = (idealClass I hI)^2) :
    NumberField.classNumber K = 3 := by
  unfold NumberField.classNumber
  apply class_number_of_generation I hI hc hn
  intro C
  obtain ⟨J,rfl,hJ⟩ := small_ideal_representative hrank hreal hdisc C
  exact hsmall J hJ

end Curvy.CubicClassGroup
