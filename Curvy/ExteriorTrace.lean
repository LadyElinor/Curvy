module

public import Curvy.ExteriorBoundary
public import Curvy.ExteriorReturns
public import Curvy.GeometryTrace

/-! # Recover the trace using the filtration on the new cohomology -/

@[expose] public section
namespace Curvy.Descent
open Geometry Complex Contour Filter Topology
open scoped ContDiff
noncomputable section

variable (D : Levels)

def Spec := {s : ℂ // ¬ IsUnit (descend D (shift s))}

/-- The first stationary power measures the length of the local filtration. -/
def stationary (s : ℂ) (k : ℕ) :=
  (descend D (shift s))^(k+1) ∣ (descend D (shift s))^k

open Classical in
def lengthAt (s : ℂ) := sInf {k : ℕ | stationary D s k}

theorem stationary_iff (s : ℂ) (k : ℕ) :
    stationary D s k ↔ depth s ≤ k := by
  rw [← not_lt, ← active_iff, active, not_not]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨degree_one D x, ?_⟩
    have he := congrArg (degree_one D) hx
    rw [map_pow, map_mul, map_pow, degree_one_apply] at he
    exact he
  · rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := (degree_one D).surjective x
    refine ⟨y, (degree_one D).injective ?_⟩
    rw [map_pow, map_mul, map_pow, degree_one_apply]
    exact hx

theorem length_eq (s : ℂ) : lengthAt D s = depth s := by
  unfold lengthAt
  simp_rw [stationary_iff]
  exact csInf_Ici

theorem spec_iff (s : ℂ) :
    ¬ IsUnit (descend D (shift s)) ↔ riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 := by
  rw [← MulEquiv.isUnit_map (degree_one D), degree_one_apply]
  exact point_iff s

def spectrumEquiv : Spec D ≃ Point where
  toFun z := ⟨z.val, (point_iff _).mpr ((spec_iff D _).mp z.property)⟩
  invFun z := ⟨z.val, (spec_iff D _).mpr ((point_iff _).mp z.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem multiplicity (z : Spec D) :
    lengthAt D z.val = analyticOrderNatAt riemannZeta z.val := by
  rw [length_eq]
  exact depth_eq (spectrumEquiv D z)

def contribution (g : ℝ → ℂ) (z : Spec D) :=
  (lengthAt D z.val : ℂ) * test g z.val

theorem trace_transport {g : ℝ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g)
    (z : Spec D) :
    contribution D g z =
      (graded z.val (degree_one D (descend D (multiplier hg hc)))).trace := by
  rw [degree_one_apply, graded_trace, contribution, length_eq]
  rfl

theorem contribution_eq {g : ℝ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g)
    (z : Spec D) : contribution D g z = block hg hc (spectrumEquiv D z) := by
  rw [contribution, length_eq, block, integrated, graded_trace, test_eq]
  rfl

/-- The two sums are over algebraic spectral values and prime repetitions.
The finite boundary matrix is the action on the quotient of missing inputs. -/
theorem cohomological_trace {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    HasSum (contribution D (liftTest g))
      ((∑' r, (returnTerm (fun r => D r.1) g r : ℂ)) +
        phaseTerm (liftTest g) +
        (boundaryMatrix D (multiplier (lift_smooth hg).continuous (lift_compact hc))).trace) := by
  rw [boundary_trace, show contribution D (liftTest g) =
      block (lift_smooth hg).continuous (lift_compact hc) ∘ spectrumEquiv D from
        funext (contribution_eq D _ _), Equiv.hasSum_iff]
  exact trace_formula (fun r => D r.1) hg hc

/-- Use the centered coefficients of the two logarithmic derivatives.
Only the individual coefficients are evaluated on the critical line. -/
def signedCoefficient (g : ℝ → ℝ) (r : Packet) :=
  forwardReturn D r.1 (1/2) r.2 * g (time r) -
    reverseReturn D r.1 (1/2) r.2 * g (-time r)

theorem determinant_trace {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Summable (signedCoefficient D g) ∧
    HasSum (contribution D (liftTest g))
      ((∑' r, signedCoefficient D g r) + phaseTerm (liftTest g) +
        (boundaryMatrix D (multiplier (lift_smooth hg).continuous (lift_compact hc))).trace) := by
  have he : signedCoefficient D g = fun r => (returnTerm (fun r => D r.1) g r : ℂ) := by
    funext r
    exact centered_returns D r.1 g r.2
  rw [he]
  exact ⟨(local_parts _ hg hc).1.summable, cohomological_trace D hg hc⟩

end
end Curvy.Descent
