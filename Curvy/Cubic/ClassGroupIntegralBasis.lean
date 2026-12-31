module

public import Curvy.Cubic.ClassGroupMinkowski
public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.RingTheory.QuadraticAlgebra

/-! # The maximal quadratic order of discriminant 229 -/

@[expose] public section
namespace Curvy.CubicClassGroup
open NumberField NumberField.InfinitePlace

abbrev Field229 := QuadraticAlgebra ℚ (57 : ℚ) (1 : ℚ)

set_option maxRecDepth 10000 in
theorem discr229_fundamental :
    Int.IsFundamentalDiscr (QuadraticAlgebra.discr (57 : ℤ) 1) := by
  have h : Prime (229 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  rw [show QuadraticAlgebra.discr (57 : ℤ) 1 = 4 * 57 + 1 by norm_num [QuadraticAlgebra.discr_def]]
  apply Int.isFundamentalDiscr_four_mul_add_one.mpr
  exact h.squarefree

instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (57 : ℚ) 1)) := ⟨by
  rw [show QuadraticAlgebra.discr (57 : ℚ) 1 = ((229 : ℤ) : ℚ) by norm_num [QuadraticAlgebra.discr_def],
    Rat.isSquare_intCast_iff]
  rintro ⟨n, hn⟩
  have h₁ : -16 < n := by nlinarith
  have h₂ : n < 16 := by nlinarith
  interval_cases n <;> norm_num at hn⟩

noncomputable instance : Field Field229 := inferInstance
instance : NumberField Field229 := NumberField.of_module_finite ℚ Field229

noncomputable def integerEquiv : Order229 ≃ₐ[ℤ] 𝓞 Field229 :=
  QuadraticAlgebra.Int.algEquivIntegralClosure discr229_fundamental

noncomputable def integralBasis229 : Module.Basis (Fin 2) ℤ (𝓞 Field229) :=
  (QuadraticAlgebra.basis (57 : ℤ) 1).map integerEquiv.toLinearEquiv

theorem degree229 : Module.finrank ℚ Field229 = 2 := by
  rw [Module.finrank_eq_card_basis (QuadraticAlgebra.basis (57 : ℚ) 1)]
  decide

theorem discriminant229 : NumberField.discr Field229 = 229 := by
  rw [← NumberField.discr_eq_discr Field229 integralBasis229]
  change Algebra.discr ℤ (integerEquiv ∘ (QuadraticAlgebra.basis (57 : ℤ) 1)) = _
  rw [← Algebra.discr_eq_discr_of_algEquiv (QuadraticAlgebra.basis (57 : ℤ) 1) integerEquiv,
    Algebra.discr_quadraticAlgebra]
  norm_num [QuadraticAlgebra.discr_def]

theorem complexPlaces229 : nrComplexPlaces Field229 = 0 := by
  have h := card_add_two_mul_card_eq_rank Field229
  rw [degree229] at h
  have hs := sign_discr Field229
  rw [discriminant229] at hs
  have hb : nrComplexPlaces Field229 ≤ 1 := by omega
  interval_cases hr : nrComplexPlaces Field229 <;> simp_all

end Curvy.CubicClassGroup
