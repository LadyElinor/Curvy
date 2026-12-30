module

public import Curvy.Twisted.Contour
public import Curvy.Twisted.Phase

/-! # The two packet sums and the finite twisted cohomological trace -/

@[expose] public section
namespace Curvy.Twisted
open Geometry Descent Contour Complex DirichletCharacter
open scoped Real
noncomputable section

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (D : Levels)

/-- The horizontal sides use continuation. The vertical sides use the two
absolutely convergent packet sums, with their respective archimedean terms. -/
def rectangle (χ : DirichletCharacter ℂ N) (R : ℝ) (f : E) :=
  let g := fun z => logDeriv (completedLFunction χ) z * f.val z
  across g (-1/2) (3/2) (-R) - across g (-1/2) (3/2) R +
    I * segment (fun z => rightSignal D χ z * f.val z) (3/2) R -
    I * segment (fun z => leftSignal D χ z * f.val z) (-1/2) R

theorem packet_trace (hχ : χ ≠ 1) (hp : χ.IsPrimitive) {R : ℝ}
    (hr : 0 < R) (hc : clear χ R) (f : E) :
    rectangle D χ R f = 2 * π * I * window D hχ hp R (descend D χ f) := by
  let g := fun z => logDeriv (completedLFunction χ) z * f.val z
  have hR : segment g (3/2) R = segment (fun z => rightSignal D χ z * f.val z) (3/2) R := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [g]
    rw [right_signal D hχ (s := line (3/2) t) (by rw [line_re]; norm_num)]
  have hL : segment g (-1/2) R = segment (fun z => leftSignal D χ z * f.val z) (-1/2) R := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [g]
    rw [left_signal D hχ hp (s := line (-1/2) t) (by rw [line_re]; norm_num)]
  rw [← finite_trace D hχ hp hr hc, Contour.boundary]
  unfold rectangle
  rw [← hR, ← hL]

/-- A cohomological check on all four terms together. -/
theorem vanishes_on_boundary (hχ : χ ≠ 1) (hp : χ.IsPrimitive) {R : ℝ}
    (hr : 0 < R) (hc : clear χ R) (x : pairs D χ) :
    rectangle D χ R (d D χ x) = 0 := by
  have hz : descend D χ (d D χ x) = descend D χ 0 := by
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (LinearMap.mem_range_self _ x)
  rw [packet_trace D hχ hp hr hc, hz, window]
  simp_rw [trace]
  simp

theorem quartic_trace {R : ℝ} (hr : 0 < R) (hc : clear quartic R) (f : E) :
    rectangle D quartic R f =
      2 * π * I * window D quartic_ne primitive R (descend D quartic f) :=
  packet_trace D quartic_ne primitive hr hc f

end
end Curvy.Twisted
