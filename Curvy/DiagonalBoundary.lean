module

public import Curvy.HeightBoundary
public import Mathlib.Order.Filter.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-! # Passing from finite lists of odd primes to the entire scalar image

A finite cutoff at each point can tend to all indices along the filter.
On a noncentral phase sector use the primes up to the finite dyadic
height. Odd returns leave that cutoff unchanged.
-/

@[expose] public section

namespace Curvy.HeightBoundary

open Filter

variable {X I : Type*} (L : Filter X) (D : I → X → X) (s : X → Finset I)

/-- One primitive for all non-witness coordinates. The increment hypothesis
is uniform over the active finite list at a point, for each fixed return. -/
theorem scalar_primitive [DecidableEq I] (b : I → ℚ) (H : I → X → ℚ)
    (exhaust : ∀ p, ∀ᶠ x in L, p ∈ s x ∧ s (D p x) = s x)
    (inc : ∀ p, ∀ᶠ x in L, ∀ q ∈ s x, b q ≠ 0 →
      H q (D p x) - H q x = if p = q then 1 else 0) :
    ∃ f : X → ℚ, ∀ p, ∀ᶠ x in L, f (D p x) - f x = b p := by
  refine ⟨fun x => ∑ q ∈ s x, b q * H q x, fun p => ?_⟩
  filter_upwards [exhaust p, inc p] with x hs hh
  rw [hs.2, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ q ∈ s x, if p = q then b q else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hz : b q = 0
      · simp [hz]
      · rw [← mul_sub, hh q hq hz, mul_ite, mul_one, mul_zero]
    _ = b p := by simp [Finset.sum_ite_eq, hs.1]

variable [LinearOrder I] (c : I → I → ℚ) (h : I → X → Height)

/-- The term contributed by row p to component q of the primitive.
Only entries of c strictly above the diagonal are read. -/
def entry (p q : I) (x : X) : ℚ :=
  if p < q then c p q * left (h p x) (h q x)
  else if q < p then -(c q p * right (h q x) (h p x)) else 0

def diagonal (q : I) (x : X) : ℚ := ∑ p ∈ s x, entry c h p q x

theorem component (p q : I) (hne : p ≠ q) (x : X)
    (hs : p ∈ s x ∧ s (D p x) = s x)
    (hi : ∀ r, p ≠ r → h r (D p x) = h r x) :
    diagonal s c h q (D p x) - diagonal s c h q x =
      entry c h p q (D p x) - entry c h p q x := by
  unfold diagonal
  rw [hs.2, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_single_of_mem p hs.1
  intro r _ hr
  simp only [entry, hi r (Ne.symm hr), hi q hne, sub_self]

/-- A simultaneous primitive for an arbitrary array, without interchanging
a filtered colimit and an infinite product of cochains. -/
theorem full_pair_boundary
    (exhaust : ∀ p, ∀ᶠ x in L, p ∈ s x ∧ s (D p x) = s x)
    (inc : ∀ p, ∀ᶠ x in L, h p (D p x) = next (h p x) ∧
      ∀ r, p ≠ r → h r (D p x) = h r x)
    (single : ∀ p q, p < q → ∀ᶠ x in L, h p x ≠ none ∨ h q x ≠ none)
    (p q : I) (hpq : p < q) :
    ∀ᶠ x in L, dOne D (diagonal s c h) p q x = c p q := by
  filter_upwards [exhaust p, exhaust q, inc p, inc q, single p q hpq] with x sp sq ip iq hs
  rw [dOne, component D s c h p q hpq.ne x sp ip.2,
    component D s c h q p hpq.ne' x sq iq.2]
  simp only [entry, hpq, hpq.not_gt, ite_true, ite_false, ip.1, ip.2 q hpq.ne,
    iq.1, iq.2 p hpq.ne']
  calc
    _ = c p q * ((left (next (h p x)) (h q x) - left (h p x) (h q x)) +
        (right (h p x) (next (h q x)) - right (h p x) (h q x))) := by ring
    _ = c p q := by rw [split_unit _ _ hs, mul_one]

end Curvy.HeightBoundary
