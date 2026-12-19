module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic

/-! # Finite divided-difference matrix identities

Algebraic part of CCM, arXiv:2511.22755v1, Lemmas 5.2 and 5.4.
A positive shifted form, simple even ground state, and analytic
convergence are independent hypotheses, not established here.
-/

@[expose] public section
namespace Curvy.FiniteSpectralQuotient

open Finset Matrix
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- General divided differences with a separately specified diagonal. -/
def divided (d a b : ι → K) : Matrix ι ι K :=
  fun i j => if i = j then a i else (b i - b j) / (d i - d j)

omit [Fintype ι] in
theorem entry_symmetric (d a b : ι → K) (i j : ι) :
    divided d a b i j = divided d a b j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp [divided, h, Ne.symm h]
    rw [← neg_sub (b j) (b i), ← neg_sub (d j) (d i), neg_div_neg_eq]

omit [Fintype ι] in
/-- Entry form of the rank-two commutator identity. -/
theorem commutator_entry (d a b : ι → K) (hd : Function.Injective d) (i j : ι) :
    (d i - d j) * divided d a b i j = b i - b j := by
  by_cases h : i = j
  · subst j; simp [divided]
  · simp [divided, h]
    field_simp [sub_ne_zero.mpr (hd.ne h)]

/-- Rank-one correction, normalized by the sum of the null vector. -/
def perturb (d ξ : ι → K) : Matrix ι ι K :=
  fun i j => (if i = j then d i else 0) - d i * ξ i

theorem perturb_null (d ξ : ι → K) (hs : ∑ k, ξ k = 1) (i : ι) :
    ∑ j, perturb d ξ i j * ξ j = 0 := by
  classical
  simp [perturb, sub_mul, sum_sub_distrib, ite_mul, ← mul_sum, hs]

/-- Starting with the two scalar null/orthogonality conditions, compute
the action of the shifted form on D ξ without choosing an eigenbasis. -/
theorem twisted_null (d a b ξ : ι → K) (hd : Function.Injective d)
    (hs : ∑ k, ξ k = 1) (hb : ∑ k, b k * ξ k = 0)
    (hn : ∀ i, ∑ k, divided d a b i k * ξ k = 0) (i : ι) :
    ∑ k, divided d a b i k * (d k * ξ k) = -b i := by
  have h : ∑ k, (d i - d k) * divided d a b i k * ξ k =
      ∑ k, (b i - b k) * ξ k := by
    apply sum_congr rfl
    intro k _
    rw [commutator_entry d a b hd i k]
  have hl : ∑ k, (d i - d k) * divided d a b i k * ξ k =
      d i * (∑ k, divided d a b i k * ξ k) -
        ∑ k, divided d a b i k * (d k * ξ k) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [hl, hn, mul_zero, zero_sub] at h
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hs, hb, mul_one, sub_zero] at h
  exact neg_eq_iff_eq_neg.mp h

/-- Entry of the weighted correction. This uses the explicit null
conditions (not a proof that a prime-built form has such a vector). -/
theorem weighted_entry (d a b ξ : ι → K) (hd : Function.Injective d)
    (hs : ∑ k, ξ k = 1) (hb : ∑ k, b k * ξ k = 0)
    (hn : ∀ i, ∑ k, divided d a b i k * ξ k = 0) (i j : ι) :
    (divided d a b * perturb d ξ) i j = divided d a b i j * d j + b i := by
  rw [Matrix.mul_apply]
  simp [perturb, mul_sub, sum_sub_distrib, mul_ite,
    twisted_null d a b ξ hd hs hb hn i, sub_neg_eq_add]

/-- The corrected operator is symmetric for the supplied weighted
bilinear form. Positivity and removal of its radical are separate. -/
theorem weighted_symmetric (d a b ξ : ι → K) (hd : Function.Injective d)
    (hs : ∑ k, ξ k = 1) (hb : ∑ k, b k * ξ k = 0)
    (hn : ∀ i, ∑ k, divided d a b i k * ξ k = 0) (i j : ι) :
    (divided d a b * perturb d ξ) i j =
      (divided d a b * perturb d ξ) j i := by
  rw [weighted_entry d a b ξ hd hs hb hn i j,
      weighted_entry d a b ξ hd hs hb hn j i, entry_symmetric d a b j i]
  have h := commutator_entry d a b hd i j
  linear_combination -h

end Curvy.FiniteSpectralQuotient
