module

public import Curvy.Frobenius.Trace

/-! # A two-term exterior complex with dual coefficient systems

The two archimedean factors are parameters. Reflection exchanges both
the factors and the representations. A nonzero global section for a
particular twist would require a compatible choice of those factors.
-/

@[expose] public section
namespace Curvy.Frobenius
open Geometry Descent
open scoped LSeries.notation
noncomputable section

def turn (x : E × E) : E × E := (mirror x.1, mirror x.2)

@[simp] theorem turn_twice (x : E × E) : turn (turn x) = x := by simp [turn]

namespace Circle
variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
variable (S : Circle G ι) (D : Levels) (A B : ℂ → ℂ)

/-- Evaluate the product only on the right open half-plane. -/
def restriction (x : E × E) : Prop :=
  ∀ s : ℂ, 1 < s.re →
    x.2.val s = x.1.val s * (A s * ∏' p, S.rightFactor p (D p) s)

theorem opposite_restriction (x : E × E) :
    S.dual.restriction D B (turn x) ↔
      ∀ s : ℂ, s.re < 0 →
        x.2.val s = x.1.val s * (B (1-s) * ∏' p, S.leftFactor p (D p) s) := by
  constructor
  · intro h s hs
    have he := h (1-s) (by simp; linarith)
    simpa only [turn, mirror_apply, sub_sub_cancel, left_reflection] using he
  · intro h s hs
    have he := h (1-s) (by simp; linarith)
    simpa only [turn, mirror_apply, sub_sub_cancel, left_reflection] using he

/-- Degree zero consists of entire pairs meeting both restrictions. -/
def pairs : Submodule E (E × E) where
  carrier := {x | S.restriction D A x ∧ S.dual.restriction D B (turn x)}
  zero_mem' := by
    constructor <;> intro s _ <;> exact (zero_mul _).symm
  add_mem' := by
    intro x y hx hy
    constructor
    · intro s hs
      change x.2.val s + y.2.val s = (x.1.val s + y.1.val s) * _
      rw [add_mul, hx.1 s hs, hy.1 s hs]
    · intro s hs
      change (turn x).2.val s + (turn y).2.val s = ((turn x).1.val s + (turn y).1.val s) * _
      rw [add_mul, hx.2 s hs, hy.2 s hs]
  smul_mem' := by
    intro c x hx
    constructor
    · intro s hs
      change c.val s * x.2.val s = (c.val s * x.1.val s) * _
      rw [hx.1 s hs, mul_assoc]
    · intro s hs
      change (mirror c).val s * (turn x).2.val s =
        ((mirror c).val s * (turn x).1.val s) * _
      rw [hx.2 s hs, mul_assoc]

def boundary : ↥(S.pairs D A B) →ₗ[E] E :=
  (LinearMap.snd E E E).comp (S.pairs D A B).subtype

def reflected (x : S.pairs D A B) : S.dual.pairs D B A :=
  ⟨turn x.val, x.property.2, by rw [dual_dual, turn_twice]; exact x.property.1⟩

theorem boundary_reflected (x : S.pairs D A B) :
    S.dual.boundary D B A (S.reflected D A B x) = reflection (S.boundary D A B x) := rfl

theorem restriction_independent (D' : Levels) : S.restriction D A = S.restriction D' A := by
  funext x
  simp only [restriction, rightFactor, det_right]

theorem pairs_conjugate (a : Nat.Primes → G) :
    (S.conjugate a).pairs D A B = S.pairs D A B := by
  ext x
  change ((S.conjugate a).restriction D A x ∧ (S.conjugate a).dual.restriction D B (turn x)) ↔
    (S.restriction D A x ∧ S.dual.restriction D B (turn x))
  simp only [restriction, rightFactor, det_right, conjugate_dual, conjugate_euler]

theorem pairs_independent (D' : Levels) : S.pairs D A B = S.pairs D' A B := by
  ext x
  change (S.restriction D A x ∧ S.dual.restriction D B (turn x)) ↔
    (S.restriction D' A x ∧ S.dual.restriction D' B (turn x))
  rw [S.restriction_independent D A D', S.dual.restriction_independent D B D']

end Circle

variable (D : Levels)

theorem scalar_factor (p : Nat.Primes) (s : ℂ) :
    scalar.rightFactor p (D p) s = forwardFactor D s p := by
  rw [Circle.rightFactor, Circle.det_right, Circle.euler, Matrix.det_fin_one]
  simp [scalar, Circle.localMatrix, forwardFactor, det_pencil]

theorem scalar_dual : scalar.dual = scalar := by
  unfold Circle.dual
  congr 1
  ext g : 1
  simp [scalar]

theorem scalar_pairs : scalar.pairs D gaussian gaussian = sections D := by
  ext x
  change (scalar.restriction D gaussian x ∧ scalar.dual.restriction D gaussian (turn x)) ↔
    (Right D x.1 x.2 ∧ Left D x.1 x.2)
  rw [scalar_dual, mirror_left]
  simp only [Circle.restriction, turn, scalar_factor, Right, rightValue]

/-- Chain identification in the original scalar case, with identity in degree one. -/
def scalar_equiv : ↥(scalar.pairs D gaussian gaussian) ≃ₗ[E] C₀ D :=
  LinearEquiv.ofEq _ _ (scalar_pairs D)

-- Abstract the two submodules so that kernel replay need not unfold the Euler products.
private theorem projection_of_eq {U V : Submodule E (E × E)} (h : U = V) (x : U) :
    ((LinearMap.snd E E E).comp V.subtype) (LinearEquiv.ofEq U V h x) =
      ((LinearMap.snd E E E).comp U.subtype) x := by
  subst V
  rfl

theorem scalar_differential (x : scalar.pairs D gaussian gaussian) :
    differential D (scalar_equiv D x) = scalar.boundary D gaussian gaussian x :=
  projection_of_eq (scalar_pairs D) x

theorem cyclotomic_pairs {N : ℕ} (χ : DirichletCharacter ℂ N) (A B : ℂ → ℂ) (x : E × E) :
    x ∈ (cyclotomic χ).pairs D A B ↔
      (∀ s : ℂ, 1 < s.re → x.2.val s = x.1.val s * (A s * LSeries ↗χ s)) ∧
      (∀ s : ℂ, s.re < 0 → x.2.val s = x.1.val s * (B (1-s) * LSeries ↗(χ⁻¹) (1-s))) := by
  change ((cyclotomic χ).restriction D A x ∧ (cyclotomic χ).dual.restriction D B (turn x)) ↔ _
  rw [Circle.opposite_restriction]
  apply and_congr
  · unfold Circle.restriction
    exact forall_congr' fun s => forall_congr' fun hs => by rw [(cyclotomic_product χ D hs).tprod_eq]
  · exact forall_congr' fun s => forall_congr' fun hs => by rw [(cyclotomic_left_product χ D hs).tprod_eq]

end
end Curvy.Frobenius
