module

public import Curvy.ExteriorCohomology

/-! # Missing inputs form the two boundary characters -/

@[expose] public section
namespace Curvy.Descent
open Geometry Complex Contour MeasureTheory
noncomputable section

variable (D : Levels)

def input : C₀ D →ₗ[E] E := (LinearMap.fst E E E).comp (sections D).subtype

theorem input_range (f : E) :
    f ∈ LinearMap.range (input D) ↔ f.val 0 = 0 ∧ f.val 1 = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact moments D x.property.1
  · intro h
    obtain ⟨g,rfl⟩ := (moments_iff f).mp h
    exact ⟨coordinates D g,rfl⟩

def endpoints : E →ₐ[ℂ] ℂ × ℂ where
  toFun f := (f.val 0, f.val 1)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem endpoints_surjective : Function.Surjective endpoints := by
  rintro ⟨a,b⟩
  refine ⟨⟨fun z => (1-z)*a + z*b, by change Differentiable ℂ _; fun_prop⟩, ?_⟩
  change ((1-0)*a+0*b, (1-1)*a+1*b) = (a,b)
  simp

theorem endpoints_kernel : LinearMap.range (input D) = RingHom.ker endpoints := by
  ext f
  rw [input_range, RingHom.mem_ker]
  exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

abbrev Boundary := E ⧸ LinearMap.range (input D)

def boundaryEquiv : Boundary D ≃ₐ[ℂ] ℂ × ℂ :=
  (Ideal.quotientEquivAlgOfEq ℂ (endpoints_kernel D)).trans
    (Ideal.quotientKerAlgEquivOfSurjective endpoints_surjective)

def restrictBoundary := Ideal.Quotient.mkₐ ℂ (LinearMap.range (input D))

@[simp] theorem boundary_apply (f : E) :
    boundaryEquiv D (restrictBoundary D f) = (f.val 0, f.val 1) := rfl

theorem reverse_boundary (f : E) : boundaryEquiv D (restrictBoundary D (mirror f)) =
    (boundaryEquiv D (restrictBoundary D f)).swap := by
  simp

def exponent (t : ℝ) : E :=
  ⟨fun z => exp ((z-1/2)*t), by change Differentiable ℂ _; fun_prop⟩

theorem endpoint_flow (t : ℝ) :
    boundaryEquiv D (restrictBoundary D (exponent t)) =
      (exp (-(t : ℂ)/2), exp ((t : ℂ)/2)) := by
  rw [boundary_apply]
  change (exp ((0-1/2)*t), exp ((1-1/2)*t)) = _
  ring_nf

def multiplier {g : ℝ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) : E :=
  ⟨test g, Contour.entire hg hc⟩

def boundaryMatrix (f : E) :=
  let x := boundaryEquiv D (restrictBoundary D f)
  Matrix.diagonal (fun i : Bool => if i then x.2 else x.1)

theorem boundary_trace {g : ℝ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) :
    (boundaryMatrix D (multiplier hg hc)).trace = boundary g := by
  simp only [boundaryMatrix, Matrix.trace_diagonal, Fintype.sum_bool, boundary_apply]
  change test g 1 + test g 0 = _
  rw [test_eq, test_eq, add_comm, Geometry.boundary]
  simp only [show ∀ t : ℂ, (0-1/2)*t = -t/2 by intro; ring,
    show ∀ t : ℂ, (1-1/2)*t = t/2 by intro; ring]

end
end Curvy.Descent
