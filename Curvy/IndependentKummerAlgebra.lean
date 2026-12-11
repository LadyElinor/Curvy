module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

/-! # Valuation detection and the joint triangular action

The first statements give the group-theoretic part of the valuation argument
for independent radical inputs. The existence of the arithmetic valuations,
unramifiedness, and the Kummer correspondence are separate written arguments.
The remaining statements check the triangular right-action formulas on an
arbitrary finite family of observed phase digits.
-/

@[expose] public section

namespace Curvy.IndependentKummerAlgebra

open Finset

section Valuations

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A]

/-- Coordinate valuations detect every exponent in an integral linear relation.
Use additive notation for the multiplicative group of a field: addition is
multiplication and integer scalar multiplication is an integral power. -/
theorem valuation_detects_exponents (v : ι → A →+ ℤ) (q : ι → A)
    (hv : ∀ i j, v i (q j) = if i = j then 1 else 0)
    (a : ι → ℤ) (i : ι) :
    v i (∑ j, a j • q j) = a i := by
  simp [map_sum, map_zsmul, hv]

/-- An N-th power relation forces all prime exponents to be multiples of N.
This criterion includes N=0; the arithmetic application has N=2^n. -/
theorem valuation_independence (v : ι → A →+ ℤ) (q : ι → A)
    (hv : ∀ i j, v i (q j) = if i = j then 1 else 0)
    (a : ι → ℤ) (x : A) (N : ℕ)
    (h : ∑ j, a j • q j = N • x) :
    ∀ i, (N : ℤ) ∣ a i := by
  intro i
  have hi := congrArg (v i) h
  rw [valuation_detects_exponents v q hv, map_nsmul, nsmul_eq_mul] at hi
  exact ⟨v i x, hi⟩

/-- A relation among representatives in [0,N) is therefore trivial. -/
theorem reduced_relation_trivial (v : ι → A →+ ℤ) (q : ι → A)
    (hv : ∀ i j, v i (q j) = if i = j then 1 else 0)
    (a : ι → ℤ) (x : A) (N : ℕ)
    (h : ∑ j, a j • q j = N • x)
    (ha : ∀ i, 0 ≤ a i ∧ a i < N) : ∀ i, a i = 0 := by
  intro i
  exact Int.eq_zero_of_dvd_of_nonneg_of_lt (ha i).1 (ha i).2
    (valuation_independence v q hv a x N h i)

end Valuations

/-- The same criterion in multiplicative notation, suitable for G=Kˣ.
The conclusion is conditional only on the displayed valuation homomorphisms;
constructing them for the cyclotomic field is not hidden in this theorem. -/
theorem multiplicative_valuation_independence
    {ι G : Type*} [Fintype ι] [DecidableEq ι] [CommGroup G]
    (v : ι → G →* Multiplicative ℤ) (q : ι → G)
    (hv : ∀ i j, (v i (q j)).toAdd = if i = j then 1 else 0)
    (a : ι → ℤ) (x : G) (N : ℕ)
    (h : ∏ j, q j ^ a j = x ^ N) : ∀ i, (N : ℤ) ∣ a i := by
  apply valuation_independence (fun i => (v i).toAdditiveLeft)
    (fun i => Additive.ofMul (q i)) hv a (Additive.ofMul x) N
  simpa only [ofMul_prod, ofMul_zpow, ofMul_pow]
    using congrArg Additive.ofMul h

section Action

variable {ι R : Type*} [CommRing R]

/-- Parameters of a cyclotomic unit and independent radical shears. -/
structure Lift (ι R : Type*) [CommRing R] where
  unit : Rˣ
  shift : ι → R

/-- Composition for automorphisms acting on roots: (e,c)(f,d)=(ef,c+ed). -/
def compose (g h : Lift ι R) : Lift ι R :=
  ⟨g.unit * h.unit, fun i => g.shift i + (g.unit : R) * h.shift i⟩

def identityLift : Lift ι R := ⟨1, fun _ => 0⟩

def inverseLift (g : Lift ι R) : Lift ι R :=
  ⟨g.unit⁻¹, fun i => -((g.unit⁻¹ : Rˣ) : R) * g.shift i⟩

/-- Observed cyclotomic and radical digits; precomposition is a right action. -/
def act (x : R × (ι → R)) (g : Lift ι R) : R × (ι → R) :=
  ((g.unit : R) * x.1, fun i => x.2 i + g.shift i * x.1)

theorem act_identity (x : R × (ι → R)) : act x identityLift = x := by
  ext <;> simp [act, identityLift]

/-- The ordering is the right-action convention induced by character precomposition. -/
theorem act_compose (x : R × (ι → R)) (g h : Lift ι R) :
    act (act x g) h = act x (compose g h) := by
  ext <;> simp [act, compose] <;> ring

theorem compose_assoc (g h t : Lift ι R) :
    compose (compose g h) t = compose g (compose h t) := by
  cases g; cases h; cases t
  simp only [compose]
  congr 1
  · exact mul_assoc _ _ _
  · funext i
    simp only [Units.val_mul]
    ring

theorem act_inverse (x : R × (ι → R)) (g : Lift ι R) :
    act (act x g) (inverseLift g) = x := by
  apply Prod.ext
  · simp [act, inverseLift]
  · funext i
    change x.2 i + g.shift i * x.1 +
      (-((g.unit⁻¹ : Rˣ) : R) * g.shift i) * ((g.unit : R) * x.1) = x.2 i
    calc
      _ = x.2 i + g.shift i * x.1 -
          (((g.unit⁻¹ : Rˣ) : R) * (g.unit : R)) * (g.shift i * x.1) := by ring
      _ = x.2 i := by simp

/-- Simultaneous dilation commutes with every integral unit/shear lift. -/
def dilate (a : R) (x : R × (ι → R)) : R × (ι → R) :=
  (a * x.1, fun i => a * x.2 i)

theorem dilation_commutes (a : R) (x : R × (ι → R)) (g : Lift ι R) :
    dilate a (act x g) = act (dilate a x) g := by
  ext <;> simp [act, dilate] <;> ring

end Action

end Curvy.IndependentKummerAlgebra
