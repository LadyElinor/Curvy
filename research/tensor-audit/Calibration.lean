module
public import Init

/-! The scalar left undetermined by agreement on tests vanishing at the identity.
    Standalone algebra. No analytic or spectral inputs. -/

namespace Calibration

open Lean.Grind
variable {R X : Type} [CommRing R]

/-- The admissible tests need only be closed under removing a multiple of the bump. -/
public structure Tests (X R : Type) [CommRing R] where
  point : X
  good : (X → R) → Prop
  bump : X → R
  unit : bump point = 1
  test : good bump
  closed : ∀ f, good f → good (fun x => f x - f point * bump x)

variable (T : Tests X R) (L M : (X → R) → R)

/-- Only the indicated direction of linearity is needed. -/
@[expose] public def Along : Prop :=
  ∀ f, T.good f → ∀ a : R,
    L (fun x => f x - a * T.bump x) = L f - a * L T.bump

public theorem defect (l : Along T L) (m : Along T M)
    (agree : ∀ f, T.good f → f T.point = 0 → L f = M f)
    (f : X → R) (hf : T.good f) :
    L f - M f = f T.point * (L T.bump - M T.bump) := by
  have e := agree _ (T.closed f hf) (by rw [T.unit]; grind)
  rw [l f hf, m f hf] at e
  grind

public theorem calibrated_iff (l : Along T L) (m : Along T M)
    (agree : ∀ f, T.good f → f T.point = 0 → L f = M f) :
    (∀ f, T.good f → L f = M f) ↔ L T.bump = M T.bump := by
  refine ⟨fun h => h _ T.test, fun e f hf => ?_⟩
  have h := defect T L M l m agree f hf
  grind

/-- The perturbation respects the same algebraic law and is invisible on the kernel. -/
public theorem shift (l : Along T L) (c : R) :
    let N := fun f : X → R => L f + f T.point * c
    Along T N ∧ (∀ f, T.good f → f T.point = 0 → N f = L f) ∧
      N T.bump - L T.bump = c := by
  dsimp only
  refine ⟨fun f hf a => ?_, fun f _ h => ?_, ?_⟩
  · dsimp only
    rw [l f hf]
    grind
  · grind
  · rw [T.unit]
    grind

/-- No bump compatibility is assumed. Both functionals must intertwine and
    pullback must preserve the marked value. Only the target needs kernel agreement. -/
public theorem refinement {Y : Type} (U : Tests Y R)
    (P : (X → R) → (Y → R)) (A B : (Y → R) → R)
    (a : Along U A) (b : Along U B)
    (agree : ∀ f, U.good f → f U.point = 0 → A f = B f)
    (test : ∀ f, T.good f → U.good (P f))
    (point : ∀ f, T.good f → P f U.point = f T.point)
    (left : ∀ f, T.good f → A (P f) = L f)
    (right : ∀ f, T.good f → B (P f) = M f) :
    L T.bump - M T.bump = A U.bump - B U.bump := by
  have h := defect U A B a b agree _ (test _ T.test)
  rw [left _ T.test, right _ T.test, point _ T.test, T.unit] at h
  grind

end Calibration

namespace Calibration

open Lean.Grind
variable {R : Type} [CommRing R]

/-- A sequence from S plus finitely many exponential terms. Each term has
    a left inverse for its shift ratio, without a unit-modulus requirement. -/
public inductive Expansion (S : (Nat → R) → Prop) : (Nat → R) → Prop where
  | base {u} : S u → Expansion S u
  | add {u v : Nat → R} (r s : R) : s * r = 1 →
      (∀ n, v (n+1) = r * v n) → Expansion S u → Expansion S (fun n => u n + v n)

@[expose] public def filterStep (a : R) (u : Nat → R) (n : Nat) :=
  u (n+1) - a * u n

/-- A defect confined to the zeroth sample cannot have this expansion.
    In the base case the return property is an explicit hypothesis. -/
public theorem noImpulse {S : (Nat → R) → Prop}
    (stable : ∀ u, S u → ∀ a, S (filterStep a u))
    (returns : ∀ u, S u → (∀ n, u (n+1) = 0) → u 0 = 0)
    {u : Nat → R} (e : Expansion S u) (tail : ∀ n, u (n+1) = 0) :
    u 0 = 0 := by
  suffices ∀ F : (Nat → R) → (Nat → R),
      (∀ w, S w → S (F w)) →
      (∀ v w n, F (fun i => v i + w i) n = F v n + F w n) →
      (∀ v r, (∀ n, v (n+1) = r * v n) → ∀ n, F v (n+1) = r * F v n) →
      (∀ n, F u (n+1) = 0) → F u 0 = 0 from
    this id (fun _ h => h) (fun _ _ _ => rfl) (fun _ _ h => h) tail
  clear tail
  induction e with
  | base h => exact fun _ hs _ _ => returns _ (hs _ h)
  | @add u v r s inv geom _ ih =>
    intro F hs add mult ht
    have hv := mult v r geom
    have hz : filterStep r (F u) 0 = 0 := by
      apply ih (fun w => filterStep r (F w)) (fun w h => stable _ (hs w h) r)
      · intro x y n
        simp only [filterStep, add]
        grind
      · intro w a hw n
        unfold filterStep
        rw [mult w a hw (n+1), mult w a hw n]
        grind
      · intro n
        have h₁ := ht n
        have h₂ := ht (n+1)
        rw [add] at h₁ h₂
        unfold filterStep
        have := hv (n+1)
        grind
    have h := ht 0
    rw [add] at h ⊢
    unfold filterStep at hz
    have := hv 0
    grind

end Calibration
