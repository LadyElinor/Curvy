module

public import Curvy.Twisted.Complex

/-! # An explicit nonzero trace before archimedean completion

Postcomposing the completed boundary with reciprocal gamma gives the
ordinary Dirichlet L-function. Its simple trivial zero at −1 supplies
an unconditional test of the cohomological action and its orientation.
-/

@[expose] public section
namespace Curvy.Twisted
open Geometry Descent Frobenius Complex DirichletCharacter Filter Topology
open scoped Real
noncomputable section

def reciprocal : E :=
  ⟨fun s => (Gammaℝ (s+1))⁻¹, differentiable_Gammaℝ_inv.comp (by fun_prop :
    Differentiable ℂ (fun z : ℂ => z+1))⟩

def ordinary : EntireLayers where
  u := ⟨LFunction quartic, differentiable_LFunction quartic_ne⟩
  base := 2
  nonzero := LFunction_ne_zero_of_one_le_re quartic (.inl quartic_ne) (by norm_num)

theorem ordinary_symbol : ordinary.u = reciprocal * (layers quartic_ne).u := by
  apply Subtype.ext
  funext z
  change LFunction quartic z = (Gammaℝ (z+1))⁻¹ * completedLFunction quartic z
  rw [LFunction_eq_completed_div_gammaFactor _ _ (.inr (by decide)),
    odd.gammaFactor_def, div_eq_mul_inv, mul_comm]

theorem completed_at_neg_one : completedLFunction quartic (-1) ≠ 0 := by
  intro he
  have h := (strip quartic_ne primitive he).1
  norm_num at h

/-- The functional equation for the real gamma factor extracts exactly one
copy of z + 1. The remaining factor is analytic and nonzero at −1. -/
theorem simple : ordinary.depth (-1) = 1 := by
  let g := fun z => completedLFunction quartic z * (Gammaℝ (z+1+2))⁻¹ / 2 / (π : ℂ)
  have hd : Differentiable ℂ g :=
    (((differentiable_completedLFunction quartic_ne).mul
      (differentiable_Gammaℝ_inv.comp (by fun_prop :
        Differentiable ℂ (fun z : ℂ => z+1+2)))).div_const _).div_const _
  have he : analyticOrderAt (LFunction quartic) (-1) = ((1 : ℕ) : ℕ∞) := by
    apply ((differentiable_LFunction quartic_ne).analyticAt _).analyticOrderAt_eq_natCast.mpr
    refine ⟨g, hd.analyticAt _, ?_, .of_forall fun z => ?_⟩
    · have hh : Gammaℝ ((-1 : ℂ)+1+2) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num)
      exact div_ne_zero (div_ne_zero (mul_ne_zero completed_at_neg_one (inv_ne_zero hh))
        (by norm_num)) (by exact_mod_cast Real.pi_ne_zero)
    · by_cases h : z+1 = 0
      · have hz : z = -1 := by linear_combination h
        rw [hz, sub_self, pow_one, zero_smul]
        simpa using odd.LFunction_neg_two_mul_nat_sub_one 0
      rw [LFunction_eq_completed_div_gammaFactor _ _ (.inr (by decide)), odd.gammaFactor_def,
        pow_one, smul_eq_mul, sub_neg_eq_add]
      unfold g
      rw [Gammaℝ_add_two h, inv_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
  change (analyticOrderAt (LFunction quartic) (-1)).toNat = 1
  rw [he]
  rfl

variable (D : Levels)

/-- Keep exactly the original space of twisted pairs as inputs. -/
def ordinaryBoundary : ↥(pairs D quartic) →ₗ[E] E :=
  (LinearMap.mul E E reciprocal).comp (d D quartic)

theorem ordinary_image : LinearMap.range (ordinaryBoundary D) = ordinary.ideal := by
  ext b
  rw [LinearMap.mem_range, EntireLayers.ideal, Ideal.mem_span_singleton, ordinary_symbol]
  constructor
  · rintro ⟨⟨⟨a,b⟩,h⟩,rfl⟩
    refine ⟨a,?_⟩
    change reciprocal * b = _
    rw [(graph D quartic_ne primitive a b).mp h, mul_assoc]
  · rintro ⟨a,rfl⟩
    exact ⟨⟨_,(graph D quartic_ne primitive a _).mpr rfl⟩,(mul_assoc _ _ _).symm⟩

def ordinaryDegreeOne : (E ⧸ (LinearMap.range (ordinaryBoundary D) : Ideal E)) ≃ₐ[ℂ]
    ordinary.Space := Ideal.quotientEquivAlgOfEq ℂ (ordinary_image D)

def localTrace (c : ℂ) :=
  (ordinary.graded (-1) (ordinaryDegreeOne D
    (algebraMap ℂ (E ⧸ (LinearMap.range (ordinaryBoundary D) : Ideal E)) c))).trace

theorem localTrace_eq (c : ℂ) : localTrace D c = c := by
  rw [localTrace, AlgEquiv.commutes, ← AlgHom.commutes ordinary.project,
    ordinary.graded_trace, simple]
  change ((1 : ℕ) : ℂ) * c = c
  simp

def first : Nat.Primes × ℕ := (⟨2, by decide⟩, 0)

/-- The first packet at 2 gives a nonreal trace. Inverse transport changes
its sign. This layer is absent from the completed trace. -/
theorem nonzero_trace :
    let a := (cyclotomic quartic).character first
    let b := (cyclotomic quartic⁻¹).character first
    localTrace D a ^ 2 = -1 ∧ localTrace D b = -localTrace D a ∧
      localTrace D a ≠ 0 ∧ (layers quartic_ne).depth (-1) = 0 := by
  have h (χ : DirichletCharacter ℂ 5) : (cyclotomic χ).character first = χ 2 := by
    rw [cyclotomic_character]
    change χ ((2 : ℕ) : ZMod 5) = _
    rw [Nat.cast_ofNat]
  dsimp only
  rw [h, h, localTrace_eq, localTrace_eq]
  refine ⟨square_two, inverse_two, ?_, ?_⟩
  · intro e
    have he := square_two
    norm_num [e] at he
  · change (analyticOrderAt (completedLFunction quartic) (-1)).toNat = 0
    rw [analyticOrderAt_eq_zero.mpr (.inr completed_at_neg_one)]
    rfl

end
end Curvy.Twisted
