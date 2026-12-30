module

public import Curvy.Cubic.Products
public import Curvy.Frobenius.LabelCohomology

/-! # Traces on the label cohomology of the cubic system -/

@[expose] public section
namespace Curvy.CubicField
open Frobenius Descent
noncomputable section

/-- Choose the invariant rank before taking the trace. -/
def cohomologyTrace (p : Nat.Primes) (k : ℕ) : ℂ :=
  if p.val = 229 then
    LinearMap.trace ℂ (Label.H (Fin 1)) (Label.induced line p k)
  else
    LinearMap.trace ℂ (Label.H (Fin 2)) (Label.induced main p k)

theorem on_kernel (p : Nat.Primes) (k : ℕ) : cohomologyTrace p k = returns (p,k) := by
  rw [cohomologyTrace, Label.trace, Label.trace, returns]
  by_cases h : p.val = 229
  · rw [ite_eq_left h, main.omitted p k (ite_eq_left h), zero_add]
  · rw [ite_eq_right h, line.omitted p k (ite_eq_right h), add_zero]

theorem nontrivial :
    cohomologyTrace p₂ 0 = 0 ∧ cohomologyTrace p₂ 1 = 2 ∧
    cohomologyTrace p₃ 0 = -1 ∧ ∀ k, cohomologyTrace bad k = 1 := by
  simp_rw [on_kernel]
  exact ⟨two.1, two.2.1, three.1, at_229.1⟩

/-- All the local kernel traces, with the forward weights, sum to the
logarithmic derivative of the corrected product. -/
theorem cohomology_sum (D : Levels) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun r : Nat.Primes × ℕ =>
      cohomologyTrace r.1 r.2 * forwardReturn D r.1 s r.2) (logDeriv (right D) s) := by
  have he : (fun r : Nat.Primes × ℕ =>
      cohomologyTrace r.1 r.2 * forwardReturn D r.1 s r.2) =
      (fun r => main.rightReturn D s r + line.rightReturn D s r) := by
    funext ⟨p,k⟩
    rw [on_kernel, packets]
  rw [he]
  exact (right_trace D hs).2

end
end Curvy.CubicField
