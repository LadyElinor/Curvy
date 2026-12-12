module

public import Curvy.ExteriorContinuation

/-! # Cohomology of the exterior complex and the action of time reversal -/

@[expose] public section
namespace Curvy.Descent
open Geometry Complex
noncomputable section

variable (D : Levels)

/-- Coordinates on degree zero, obtained after solving the exterior problem. -/
def param : E →ₗ[E] C₀ D where
  toFun f := ⟨(poles*f, relation*f), (section_iff D _ _).mpr
    ⟨f, ⟨rfl,rfl⟩, fun _ h => pole_cancel h.1.symm⟩⟩
  map_add' f g := by
    apply Subtype.ext
    exact Prod.ext (mul_add _ _ _) (mul_add _ _ _)
  map_smul' c f := by
    apply Subtype.ext
    exact Prod.ext (mul_left_comm _ _ _) (mul_left_comm _ _ _)

theorem param_bijective : Function.Bijective (param D) := by
  constructor
  · intro f g h
    exact pole_cancel (congrArg (fun x : C₀ D => x.val.1) h)
  · rintro ⟨⟨a,b⟩,h⟩
    obtain ⟨f,⟨ha,hb⟩,_⟩ := (section_iff D a b).mp h
    exact ⟨f, Subtype.ext (Prod.ext ha.symm hb.symm)⟩

def coordinates : E ≃ₗ[E] C₀ D := LinearEquiv.ofBijective (param D) (param_bijective D)

theorem differential_eq (f : E) :
    differential D (coordinates D f) = relation * f := rfl

theorem degree_zero : H₀ D = ⊥ := by
  ext x
  obtain ⟨f,rfl⟩ := (coordinates D).surjective x
  rw [H₀, LinearMap.mem_ker, differential_eq, Submodule.mem_bot]
  have hz : coordinates D 0 = 0 := Subtype.ext (Prod.ext (mul_zero poles) (mul_zero relation))
  constructor
  · intro h
    have he : f = 0 := theta_cancel (h.trans (mul_zero _).symm)
    rw [he, hz]
  · intro h
    have he : f = 0 := (coordinates D).injective (h.trans hz.symm)
    rw [he, mul_zero]

theorem image_eq : LinearMap.range (differential D) = ideal := by
  ext f
  rw [LinearMap.mem_range, ideal, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨g,rfl⟩ := (coordinates D).surjective x
    exact ⟨g,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨coordinates D g,rfl⟩

def descend := Ideal.Quotient.mkₐ ℂ (LinearMap.range (differential D))

def degree_one : H₁ D ≃ₐ[ℂ] Space :=
  Ideal.quotientEquivAlgOfEq ℂ (image_eq D)

@[simp] theorem degree_one_apply (f : E) :
    degree_one D (descend D f) = project f := rfl

theorem exact_at_one (f : E) :
    descend D f = 0 ↔ ∃ x : C₀ D, differential D x = f := by
  exact Ideal.Quotient.eq_zero_iff_mem

theorem chain_reflection : (LinearMap.range (differential D) : Ideal E) =
    Ideal.map reflection (LinearMap.range (differential D)) := by
  ext f
  rw [Ideal.mem_map_iff_of_surjective _ reflection.surjective]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_, ⟨reverse D x,rfl⟩, mirror_twice _⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨reverse D x,rfl⟩

def involution : H₁ D ≃ₐ[ℂ] H₁ D :=
  Ideal.quotientEquivAlg _ _ reflection (chain_reflection D)

@[simp] theorem involution_apply (f : E) :
    involution D (descend D f) = descend D (mirror f) := rfl

theorem involutive : Function.Involutive (involution D) := by
  intro x
  obtain ⟨f,rfl⟩ := (show Function.Surjective (descend D) from Ideal.Quotient.mk_surjective) x
  simp

def evolution (t : ℝ) : H₁ D :=
  descend D ⟨fun z : ℂ => exp ((z-1/2)*t), by change Differentiable ℂ _; fun_prop⟩

theorem transport (t : ℝ) : degree_one D (evolution D t) = flow t := rfl

theorem time_reversal (t : ℝ) : involution D (evolution D t) = evolution D (-t) := by
  unfold evolution
  rw [involution_apply]
  congr 1
  apply Subtype.ext
  funext z
  change exp ((1-z-1/2)*t) = exp ((z-1/2)*↑(-t))
  rw [ofReal_neg]
  congr 1
  ring

end
end Curvy.Descent
