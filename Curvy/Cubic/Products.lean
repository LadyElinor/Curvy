module

public import Curvy.Cubic.Returns

/-! # Exterior logarithmic derivatives with the ramified prime restored -/

@[expose] public section
namespace Curvy.CubicField
open Descent Frobenius
noncomputable section

variable (D : Levels)

def right (s : ℂ) :=
  (∏' p, main.rightFactor p (D p) s) * (∏' p, line.rightFactor p (D p) s)

def left (s : ℂ) :=
  (∏' p, main.leftFactor p (D p) s) * (∏' p, line.leftFactor p (D p) s)

theorem factors {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (euler p ((p.val : ℂ)^(-s)))⁻¹) (right D s) := by
  have h := (main.right_product D hs).1.hasProd.mul (line.right_product D hs).1.hasProd
  simpa only [right, Circle.rightFactor, Circle.det_right, euler, mul_inv] using h

theorem right_trace {s : ℂ} (hs : 1 < s.re) :
    right D s ≠ 0 ∧ HasSum (fun r => main.rightReturn D s r + line.rightReturn D s r)
      (logDeriv (right D) s) := by
  obtain ⟨hm,tm⟩ := main.right_global D hs
  obtain ⟨hl,tl⟩ := line.right_global D hs
  have nm := (main.right_product D hs).2
  have nl := (line.right_product D hs).2
  refine ⟨mul_ne_zero nm nl, ?_⟩
  have he : logDeriv (right D) s = _ :=
    logDeriv_mul (f := fun z => ∏' p, main.rightFactor p (D p) z)
      (g := fun z => ∏' p, line.rightFactor p (D p) z) s nm nl hm hl
  rw [he]
  exact tm.add tl

theorem left_trace {s : ℂ} (hs : s.re < 0) :
    left D s ≠ 0 ∧ HasSum (fun r => main.leftReturn D s r + line.leftReturn D s r)
      (logDeriv (left D) s) := by
  obtain ⟨hm,tm⟩ := main.left_global D hs
  obtain ⟨hl,tl⟩ := line.left_global D hs
  have nm := (main.left_product D hs).2
  have nl := (line.left_product D hs).2
  refine ⟨mul_ne_zero nm nl, ?_⟩
  have he : logDeriv (left D) s = _ :=
    logDeriv_mul (f := fun z => ∏' p, main.leftFactor p (D p) z)
      (g := fun z => ∏' p, line.leftFactor p (D p) z) s nm nl hm hl
  rw [he]
  exact tm.add tl

end
end Curvy.CubicField
