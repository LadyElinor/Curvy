module

public import Curvy.Frobenius.Exterior
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # Reconstruction and cancellation in rank two

The standard representation of the permutation group on three letters
is constructed on the basis e₀ − e₂, e₁ − e₂. The conclusions concern
the specified Frobenius classes. No splitting field is assumed.
-/

@[expose] public section
namespace Curvy.Frobenius.RankTwo
open Matrix
noncomputable section

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private theorem trace_aux (A B : Mat) :
    trace (B * A * A) = trace A * trace (B * A) - A.det * trace B := by
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two]
  ring

/-- The characteristic polynomial controls the entire return sequence. -/
theorem trace_step (A : Mat) (m : ℕ) :
    trace (A ^ (m + 2)) = trace A * trace (A ^ (m + 1)) - A.det * trace (A ^ m) := by
  simpa only [pow_succ] using trace_aux A (A ^ m)

/-- Two normalized returns recover the determinant, including for trace zero. -/
theorem det_from_returns (A : Mat) :
    2 * A.det = (trace A) ^ 2 - trace (A ^ 2) := by
  have h : trace (A ^ 2) = trace A * trace A - A.det * 2 := by
    simpa using trace_step A 0
  rw [h]
  ring

/-- Thus the two weights determine the whole local Euler polynomial. -/
theorem euler_polynomial (A : Mat) (X : ℂ) :
    (1 - X • A : Mat).det =
      1 - trace A * X + ((trace A) ^ 2 - trace (A ^ 2)) / 2 * X ^ 2 := by
  rw [← det_from_returns]
  simp [det_fin_two, trace_fin_two]
  ring

theorem reconstruct {G : Type*} [Group G] (S : Circle G (Fin 2)) (p : Nat.Primes) (X : ℂ) :
    S.euler p X = 1 - S.character (p, 0) * X +
      ((S.character (p, 0)) ^ 2 - S.character (p, 1)) / 2 * X ^ 2 := by
  simpa [Circle.euler, Circle.character] using euler_polynomial (S.localMatrix p) X

def coord (a : Fin 3) (i : Fin 2) : ℂ := if a = i.castSucc then 1 else 0

private theorem expand (σ : Equiv.Perm (Fin 3)) (i : Fin 2) (b : Fin 3) :
    ∑ j : Fin 2, (coord (σ j.castSucc) i - coord (σ 2) i) * coord b j =
      coord (σ b) i - coord (σ 2) i := by
  fin_cases b <;> simp [Fin.sum_univ_two, coord]

/-- Restrict the permutation action to the sum-zero subspace. -/
def standard : Equiv.Perm (Fin 3) →* Mat where
  toFun σ := Matrix.of fun i j => coord (σ j.castSucc) i - coord (σ 2) i
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coord]
  map_mul' σ τ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Equiv.Perm.mul_apply, mul_sub,
      Finset.sum_sub_distrib, expand]
    ring

def two : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def three : Equiv.Perm (Fin 3) := two * Equiv.swap 1 2

theorem at_two : standard two = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [standard, two, coord, Equiv.swap_apply_def]

theorem at_three : standard three = !![-1, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [standard, three, two, coord, Equiv.swap_apply_def]

variable (labels : Nat.Primes → Option (Equiv.Perm (Fin 3))) (p : Nat.Primes)

def exampleCircle : Circle (Equiv.Perm (Fin 3)) (Fin 2) := ⟨standard, labels⟩

theorem transposition (h : labels p = some two) :
    (exampleCircle labels).character (p,0) = 0 ∧
    (exampleCircle labels).character (p,1) = 2 ∧
    ∀ k, (exampleCircle labels).character (p,k+2) = (exampleCircle labels).character (p,k) := by
  have hh : two ^ 2 = 1 := by decide
  have value (k : ℕ) : (exampleCircle labels).character (p,k) =
      trace (standard (two ^ (k+1))) := (exampleCircle labels).included p k h
  refine ⟨?_, ?_, ?_⟩
  · rw [value, pow_one, at_two]; norm_num [trace_fin_two]
  · rw [value, hh, map_one]; simp
  · intro k
    rw [value, value, show k + 2 + 1 = (k + 1) + 2 by omega, pow_add, hh, mul_one]

theorem three_cycle (h : labels p = some three) :
    (exampleCircle labels).character (p,0) = -1 ∧
    (exampleCircle labels).character (p,1) = -1 ∧
    (exampleCircle labels).character (p,2) = 2 ∧
    ∀ k, (exampleCircle labels).character (p,k+3) = (exampleCircle labels).character (p,k) := by
  have hh : three ^ 3 = 1 := by decide
  have value (k : ℕ) : (exampleCircle labels).character (p,k) =
      trace (standard (three ^ (k+1))) := (exampleCircle labels).included p k h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [value, pow_one, at_three]; norm_num [trace_fin_two]
  · rw [value, map_pow, at_three]
    norm_num [trace_fin_two, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [value, hh, map_one]; simp
  · intro k
    rw [value, value, show k + 3 + 1 = (k + 1) + 3 by omega, pow_add, hh, mul_one]

/-- A vanishing first trace cannot be treated as a deleted Euler factor. -/
theorem hidden_return (h : labels p = some two) :
    (exampleCircle labels).character (p,0) = 0 ∧
    (∀ X : ℂ, (exampleCircle labels).euler p X = 1 - X ^ 2) ∧
    PacketPrimeTrace.weightedCoefficient (exampleCircle labels).character (p.val ^ 2) =
      2 * (Real.log p.val : ℂ) := by
  obtain ⟨h₁,h₂,_⟩ := transposition labels p h
  refine ⟨h₁, ?_, ?_⟩
  · intro X
    rw [reconstruct, h₁, h₂]
    ring
  · rw [show p.val ^ 2 = PacketPrimeTrace.primePower (p,1) from rfl,
      Circle.coefficient, h₂]

end
end Curvy.Frobenius.RankTwo
