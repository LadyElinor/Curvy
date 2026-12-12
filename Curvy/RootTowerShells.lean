module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Tactic.NormNum

/-! # Valuation shells of the dyadic root digit

These rational-valued functions distinguish annuli of a dyadic digit. Pullback
by doubling kills the unit shell and lowers the index of every other shell.
Their span is infinite-dimensional, but each finite linear combination is
eventually killed. The arithmetic identification of these functions with
branch tests is a separate argument.
-/

@[expose] public section

namespace Curvy.RootTowerShells

/-- The origin belongs to no finite valuation shell. -/
noncomputable def shell (j : ℕ) (x : ℤ_[2]) : ℚ := by
  classical
  exact if x ≠ 0 ∧ x.valuation = j then 1 else 0

private theorem valuation_two : (2 : ℤ_[2]).valuation = 1 := PadicInt.valuation_p

@[simp] theorem shell_at_zero (j : ℕ) : shell j 0 = 0 := by simp [shell]

/-- A valuation shell is a clopen sphere, so its indicator is a degree-zero
coefficient with values in the constant rational sheaf. -/
theorem shell_isLocallyConstant (j : ℕ) : IsLocallyConstant (shell j) := by
  classical
  have hr : (2 : ℝ) ^ (-(j : ℤ)) ≠ 0 := zpow_ne_zero _ two_ne_zero
  have hcl := IsUltrametricDist.isClopen_sphere (0 : ℤ_[2]) hr
  have heq : shell j = (LocallyConstant.charFn ℚ hcl : ℤ_[2] → ℚ) := by
    funext x
    rw [LocallyConstant.coe_charFn, Set.indicator_apply]
    by_cases hx : x = 0
    · subst x
      simp [(pow_ne_zero j (two_ne_zero : (2 : ℝ) ≠ 0)).symm]
    · simp [shell, hx, PadicInt.norm_eq_zpow_neg_valuation hx]
  rw [heq]
  exact (LocallyConstant.charFn ℚ hcl).isLocallyConstant

/-- Evaluation at a power of two reads off exactly one shell coefficient. -/
theorem shell_at_pow (j i : ℕ) :
    shell j ((2 : ℤ_[2]) ^ i) = if i = j then 1 else 0 := by
  simp [shell, valuation_two, pow_ne_zero i (two_ne_zero : (2 : ℤ_[2]) ≠ 0)]

/-- The unit-shell test vanishes after one forward return. -/
theorem unit_shell_double (x : ℤ_[2]) : shell 0 (2 * x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [shell, hx, valuation_two, Nat.add_comm 1]

/-- On the other shells the forward pullback lowers the index by one. -/
theorem succ_shell_double (j : ℕ) (x : ℤ_[2]) :
    shell (j + 1) (2 * x) = shell j x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [shell, hx, valuation_two, Nat.add_comm 1]

/-- Evaluating a dependence at each distinct power of two proves independence. -/
theorem shell_linearIndependent : LinearIndependent ℚ shell := by
  apply linearIndependent_iff'.2
  intro s g h i hi
  have heval := congrFun h ((2 : ℤ_[2]) ^ i)
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, shell_at_pow, mul_ite, hi] using heval

/-- Every vector in the span of the shell tests is killed by all sufficiently
large forward powers, with a cutoff depending on the vector. -/
theorem eventually_zero_on_span {f : ℤ_[2] → ℚ} (hf : f ∈ Submodule.span ℚ (Set.range shell)) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ x : ℤ_[2], f (2 ^ m * x) = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, rfl⟩ := hf
    refine ⟨j + 1, fun m hm x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hval : (((2 : ℤ_[2]) ^ m) * x).valuation = m + x.valuation :=
        PadicInt.valuation_p_pow_mul m x hx
      have hne : m + x.valuation ≠ j := by omega
      simp [shell, hval, hne]
  | zero => exact ⟨0, fun _ _ _ ↦ rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨N, hN⟩ := hf
    obtain ⟨K, hK⟩ := hg
    exact ⟨max N K, fun m hm x ↦ by
      simp [hN m ((le_max_left _ _).trans hm) x, hK m ((le_max_right _ _).trans hm) x]⟩
  | smul a f _ hf =>
    obtain ⟨N, hN⟩ := hf
    exact ⟨N, fun m hm x ↦ by simp [hN m hm x]⟩

end Curvy.RootTowerShells
