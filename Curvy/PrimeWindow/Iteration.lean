module

public import Curvy.ReturnClasses.Shifts
public import Mathlib.LinearAlgebra.Vandermonde

/-! # Integral lifts of marked returns

Advancing both inputs with the same mark multiplies their difference
by p. The lift retains divisibility after the finite labels coalesce.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open ReturnClasses PrimeBlock Matrix
noncomputable section

def walk (p u k : ℕ) : ℤ → ℤ := (fun t : ℤ => p * (t + u))^[k]

theorem walk_sub (p u k : ℕ) (x y : ℤ) :
    walk p u k y - walk p u k x = (p:ℤ)^k * (y-x) := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    unfold walk at *
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ]
    linear_combination (p:ℤ) * ih

/-- The lifted walk reduces to the very same block used by the trace.
There is one common iteration count across all faces. -/
theorem reduce_walk {I : Type} (p : ℕ) (d u : I → ℕ) (x : I → ℤ) (k : ℕ) :
    (advance p d u)^[k] (fun i => (x i : Raw p (d i))) =
      fun i => (walk p (u i) k (x i) : Raw p (d i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    funext i
    simp [walk,advance,Function.iterate_succ_apply']

theorem block_walk {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [NeZero p]
    (d u : I → ℕ) (x : I → ℤ) (k : ℕ) (y : Labels p d) :
    (block p d u ^ k) (fun i => x i) y =
      if (fun i => (walk p (u i) k (x i) : Raw p (d i))) = y then 1 else 0 := by
  rw [PrimeBlock.iterate,reduce_walk]

/-- Every pair of columns contributes the same power, independently of
the mark. This is an exact cost in the ordinary absolute value too. -/
theorem vandermonde_walk {n : ℕ} (p u k : ℕ) (x : Fin n → ℤ) :
    (vandermonde (fun i => walk p u k (x i))).det =
      (p:ℤ)^(k * ∑ i : Fin n, (Finset.Ioi i).card) * (vandermonde x).det := by
  simp only [det_vandermonde,walk_sub,Finset.prod_mul_distrib,
    Finset.prod_const, ← Finset.prod_pow_eq_pow_sum, pow_mul]

end
end Curvy.PrimeWindow
