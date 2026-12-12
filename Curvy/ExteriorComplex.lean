module

public import Curvy.ResiduePencil
public import Curvy.GaussianPhase
public import Curvy.ThetaSpace

/-! # One two-term complex from the two exterior determinant products

Define cochains before continuing either product. No pole polynomial,
theta relation, zeta value or spectral point enters the differential.
-/

@[expose] public section
namespace Curvy.Descent
open Geometry Complex
noncomputable section

abbrev Levels := Nat.Primes → ℕ

def forwardFactor (D : Levels) (s : ℂ) (p : Nat.Primes) :=
  let _ : NeZero p.val := ⟨p.property.ne_zero⟩
  (pencil p.val (D p) s).det⁻¹

def reverseFactor (D : Levels) (s : ℂ) (p : Nat.Primes) :=
  let _ : NeZero p.val := ⟨p.property.ne_zero⟩
  (dual p.val (D p) s).det⁻¹

def rightValue (D : Levels) (s : ℂ) := gaussian s * ∏' p, forwardFactor D s p
def leftValue (D : Levels) (s : ℂ) := gaussian (1-s) * ∏' p, reverseFactor D s p

def Right (D : Levels) (a b : E) : Prop :=
  ∀ s : ℂ, 1 < s.re → b.val s = a.val s * rightValue D s

def Left (D : Levels) (a b : E) : Prop :=
  ∀ s : ℂ, s.re < 0 → b.val s = a.val s * leftValue D s

/-- Entire pairs satisfying both exterior restrictions. -/
def sections (D : Levels) : Submodule E (E × E) where
  carrier := {x | Right D x.1 x.2 ∧ Left D x.1 x.2}
  zero_mem' := by
    constructor <;> intro s _ <;> exact (zero_mul _).symm
  add_mem' := by
    intro x y hx hy
    constructor
    · intro s hs
      change x.2.val s + y.2.val s = (x.1.val s + y.1.val s) * _
      rw [add_mul, hx.1 s hs, hy.1 s hs]
    · intro s hs
      change x.2.val s + y.2.val s = (x.1.val s + y.1.val s) * _
      rw [add_mul, hx.2 s hs, hy.2 s hs]
  smul_mem' := by
    intro c x hx
    constructor
    · intro s hs
      change c.val s * x.2.val s = (c.val s * x.1.val s) * _
      rw [hx.1 s hs, mul_assoc]
    · intro s hs
      change c.val s * x.2.val s = (c.val s * x.1.val s) * _
      rw [hx.2 s hs, mul_assoc]

abbrev C₀ (D : Levels) := ↥(sections D)
abbrev C₁ := E

/-- All other degrees vanish. -/
def differential (D : Levels) : C₀ D →ₗ[E] C₁ :=
  (LinearMap.snd E E E).comp (sections D).subtype

def H₀ (D : Levels) := LinearMap.ker (differential D)
abbrev H₁ (D : Levels) := C₁ ⧸ LinearMap.range (differential D)

theorem reverse_factor (D : Levels) (s : ℂ) (p : Nat.Primes) :
    reverseFactor D s p = forwardFactor D (1-s) p := by
  simp only [reverseFactor, forwardFactor, dual, Matrix.det_transpose]

theorem left_right (D : Levels) (s : ℂ) : leftValue D s = rightValue D (1-s) := by
  simp only [leftValue, rightValue, reverse_factor]

theorem forward_independent (D D' : Levels) (s : ℂ) :
    rightValue D s = rightValue D' s := by
  simp only [rightValue, forwardFactor, det_pencil]

theorem depth_independent (D D' : Levels) : sections D = sections D' := by
  ext x
  change (Right D _ _ ∧ Left D _ _) ↔ (Right D' _ _ ∧ Left D' _ _)
  simp only [Right, Left, left_right, forward_independent D D']

/-- Reflection is defined on cochains before identifying their cohomology. -/
def mirror (f : E) : E :=
  ⟨fun z => f.val (1-z), show Differentiable ℂ _ from
    (diff f).comp (differentiable_const _ |>.sub differentiable_id)⟩

@[simp] theorem mirror_apply (f : E) (s : ℂ) : (mirror f).val s = f.val (1-s) := rfl

@[simp] theorem mirror_twice (f : E) : mirror (mirror f) = f := by
  apply Subtype.ext
  funext z
  simp

def reflection : E ≃ₐ[ℂ] E where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_twice
  right_inv := mirror_twice
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem mirror_left {D : Levels} {a b : E} : Left D a b ↔ Right D (mirror a) (mirror b) := by
  constructor
  · intro h s hs
    have he := h (1-s) (by simp; linarith)
    rwa [left_right, sub_sub_cancel] at he
  · intro h s hs
    have he := h (1-s) (by simp; linarith)
    rw [mirror_apply, mirror_apply, sub_sub_cancel] at he
    rw [left_right]
    exact he

def reverse (D : Levels) (x : C₀ D) : C₀ D :=
  ⟨(mirror x.val.1, mirror x.val.2), mirror_left.mp x.property.2,
    mirror_left.mpr (by simp only [mirror_twice]; exact x.property.1)⟩

theorem reverse_twice (D : Levels) (x : C₀ D) : reverse D (reverse D x) = x := by
  apply Subtype.ext
  simp [reverse]

theorem reverse_differential (D : Levels) (x : C₀ D) :
    differential D (reverse D x) = reflection (differential D x) := rfl

end
end Curvy.Descent
