module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Trace

/-! # Finite observations of a residual character in characteristic two

A cyclic subgroup of odd order N gives the exponent coordinate ZMod N.
Multiplication by an exponent pulls back functions on this coordinate.
The zero endomorphism factors through the trivial character at every level.
-/

@[expose] public section

namespace Curvy.ResidualCompletion

abbrev OddLevel := {n : ℕ // Odd n}

/-- Every exponent class is attained by a positive odd integer. -/
theorem odd_representative {n : ℕ} (hn : Odd n) (x : ZMod n) :
    ∃ k : ℕ, 0 < k ∧ Odd k ∧ (k : ZMod n) = x := by
  obtain ⟨a, ha⟩ := hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨t, ht⟩ | ⟨t, ht⟩ := Nat.even_or_odd x.val
  · refine ⟨x.val+n, by omega, ⟨t+a, by omega⟩, ?_⟩
    simp [Nat.cast_add]
  · exact ⟨x.val, by omega, ⟨t, ht⟩, ZMod.natCast_zmod_val x⟩

/-- Divisibility gives the canonical reduction of the exponent. -/
def reduce {m n : ℕ} (h : m ∣ n) := ZMod.castHom h (ZMod m)

theorem reduce_comp {l m n : ℕ} (hl : l ∣ m) (hm : m ∣ n) :
    (reduce hl).comp (reduce hm) = reduce (hl.trans hm) := ZMod.castHom_comp hl hm

/-- Cylinder density in the inverse system, including compatible non-unit data. -/
theorem simultaneous_odd (x : (n : OddLevel) → ZMod n.val)
    (compat : ∀ (m n : OddLevel) (h : m.val ∣ n.val), reduce h (x n) = x m)
    (tests : Finset OddLevel) :
    ∃ k : ℕ, 0 < k ∧ Odd k ∧ ∀ m ∈ tests, (k : ZMod m.val) = x m := by
  let N := ∏ m ∈ tests, m.val
  have hn : Odd N := by
    change Odd (∏ m ∈ tests, m.val)
    induction tests using Finset.induction_on with
    | empty => simp
    | insert m s h ih => simpa [Finset.prod_insert, h] using m.property.mul ih
  let n : OddLevel := ⟨N, hn⟩
  obtain ⟨k, hk, ho, he⟩ := odd_representative hn (x n)
  refine ⟨k, hk, ho, fun m hm => ?_⟩
  have hd : m.val ∣ n.val := Finset.dvd_prod_of_mem (fun j : OddLevel => j.val) hm
  calc
    _ = reduce hd (k : ZMod n.val) := (map_natCast (reduce hd) k).symm
    _ = x m := by rw [he, compat]

/-- Pullback by the indicated exponent. -/
def power {n : ℕ} (a : ZMod n) (f : ZMod n → ℚ) (x : ZMod n) : ℚ := f (a*x)

/-- All exponents commute with restriction to a coarser observation. -/
theorem power_reduce {m n : ℕ} (h : m ∣ n) (a : ZMod n) (f : ZMod m → ℚ) :
    power a (f ∘ reduce h) = power (reduce h a) f ∘ reduce h := by
  funext x
  simp [power]

theorem zero_idempotent {n : ℕ} (f : ZMod n → ℚ) :
    power 0 (power 0 f) = power 0 f := by funext x; simp [power]

/-- The zero projector is compatible with Frobenius pullback in both orders. -/
theorem frobenius_projector {n : ℕ} (f : ZMod n → ℚ) :
    power 2 (power 0 f) = power 0 f ∧ power 0 (power 2 f) = power 0 f := by
  constructor <;> funext x <;> simp [power]

/-- Invariance under the positive odd integers is equivalent to constancy
at one finite observation level. -/
theorem odd_fixed_iff {n : ℕ} (hn : Odd n) (f : ZMod n → ℚ) :
    (∀ k : ℕ, 0 < k → Odd k → power (k : ZMod n) f = f) ↔ ∀ x, f x = f 0 := by
  obtain ⟨a, ha⟩ := hn
  constructor
  · intro h x
    simpa [power] using (congrFun (h n (by omega) ⟨a, ha⟩) x).symm
  · intro h k _ _
    funext x
    exact (h _).trans (h x).symm

/-- The zero projector is evaluation at zero times the constant function one. -/
noncomputable def projector (n : ℕ) : Module.End ℚ (ZMod n → ℚ) :=
  (LinearMap.proj (R := ℚ) (φ := fun _ : ZMod n => ℚ) 0).smulRight (fun _ => 1)

theorem projector_apply {n : ℕ} (f : ZMod n → ℚ) : projector n f = power 0 f := by
  funext x
  simp [projector, power]

theorem projector_trace (n : ℕ) [NeZero n] :
    LinearMap.trace ℚ _ (projector n) = 1 := by
  simp [projector]

/-- The Galois quotient at a finite level keeps the functions fixed by
multiplication by two. -/
def frobeniusFixed (n : ℕ) : Submodule ℚ (ZMod n → ℚ) where
  carrier := {f | ∀ x, f (2*x) = f x}
  zero_mem' := by intro x; rfl
  add_mem' := by intro f g hf hg x; exact congrArg₂ (· + ·) (hf x) (hg x)
  smul_mem' := by intro c f hf x; exact congrArg (c * ·) (hf x)

/-- Composing the projection with a signed Frobenius return on the
fixed functions gives the same trace for all exponents, including zero. -/
noncomputable def signedProjection {n : ℕ} (hn : Odd n) (k : ℤ) :
    Module.End ℚ (frobeniusFixed n) :=
  let u := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hn)
  let ev := (LinearMap.proj (R := ℚ) (φ := fun _ : ZMod n => ℚ)
    (((u ^ k : (ZMod n)ˣ) : ZMod n) * 0)).comp (frobeniusFixed n).subtype
  ev.smulRight (⟨fun _ => 1, fun _ => rfl⟩ : frobeniusFixed n)

theorem signedProjection_apply {n : ℕ} (hn : Odd n) (k : ℤ) (f : frobeniusFixed n)
    (x : ZMod n) : (signedProjection hn k f).val x = f.val 0 := by
  simp [signedProjection, LinearMap.smulRight_apply, Pi.smul_apply]

theorem signedProjection_trace {n : ℕ} (hn : Odd n) (k : ℤ) :
    LinearMap.trace ℚ _ (signedProjection hn k) = 1 := by
  have : NeZero n := ⟨by obtain ⟨a, ha⟩ := hn; omega⟩
  simp [signedProjection]

/-- All units preserve the zero indicator. For n > 1 it distinguishes
zero from one, including after passage to Frobenius orbits at odd n. -/
theorem units_preserve_zero_indicator (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) :
    power (u : ZMod n) (fun x => if x = 0 then 1 else 0) =
      (fun x => if x = 0 then 1 else 0) := by
  funext x
  simp [power]

theorem zero_indicator_nonconstant {n : ℕ} (hn : 1 < n) :
    ∃ f : ZMod n → ℚ, (∀ u : (ZMod n)ˣ, power (u : ZMod n) f = f) ∧ f 0 ≠ f 1 := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  exact ⟨_, units_preserve_zero_indicator n, by simp⟩

end Curvy.ResidualCompletion
