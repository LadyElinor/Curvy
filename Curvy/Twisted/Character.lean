module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # A nonreal primitive pair of characters and its completed factors -/

@[expose] public section
namespace Curvy.Twisted
open Complex DirichletCharacter
open scoped LSeries.notation
noncomputable section

theorem exists_odd : ∃ ψ : DirichletCharacter ℂ 5, ψ.Odd := by
  obtain ⟨ψ,hψ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ
    (a := (-1 : ZMod 5)) (by decide)
  exact ⟨ψ, ψ.even_or_odd.resolve_left hψ⟩

/-- Either of the two orientations will do. We prove that the inverse is different. -/
def quartic := exists_odd.choose

theorem odd : quartic.Odd := exists_odd.choose_spec

theorem quartic_ne : quartic ≠ 1 := fun e => DirichletCharacter.Odd.not_even quartic odd (by rw [e]; exact even_one)

theorem primitive : quartic.IsPrimitive := by
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp quartic.conductor_dvd_level with h | h
  · exact (quartic_ne (quartic.eq_one_iff_conductor_eq_one.mpr h)).elim
  · exact h

theorem square_two : quartic 2 ^ 2 = -1 := by
  rw [← map_pow, show (2 : ZMod 5)^2 = -1 by decide]
  exact odd

theorem inverse_two : quartic⁻¹ 2 = -quartic 2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [MulChar.inv_apply, show Ring.inverse (2 : ZMod 5) = -2 by
    apply mul_left_cancel₀ (by decide : (2 : ZMod 5) ≠ 0)
    rw [Ring.mul_inverse_cancel _ (isUnit_iff_ne_zero.mpr (by decide))]
    decide]
  exact DirichletCharacter.Odd.eval_neg quartic _ odd

theorem different : quartic⁻¹ ≠ quartic := by
  intro h
  have he := inverse_two
  rw [h] at he
  have hz : quartic 2 = 0 := by linear_combination he / 2
  have ht := square_two
  rw [hz] at ht
  norm_num at ht

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

def reflectedFactor (χ : DirichletCharacter ℂ N) (s : ℂ) :=
  (N : ℂ)^(s - 1/2) * rootNumber χ * gammaFactor χ⁻¹ s

theorem right_completed (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    gammaFactor χ s * LSeries ↗χ s = completedLFunction χ s := by
  have hg : gammaFactor χ s ≠ 0 := by
    rcases χ.even_or_odd with h|h
    · rw [h.gammaFactor_def]
      exact Gammaℝ_ne_zero_of_re_pos (by linarith)
    · rw [h.gammaFactor_def]
      exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  rw [← LFunction_eq_LSeries χ hs,
    LFunction_eq_completed_div_gammaFactor χ s (Or.inl (by intro e; simp [e] at hs; linarith)),
    mul_div_cancel₀ _ hg]

theorem left_completed (hp : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    reflectedFactor χ s * LSeries ↗(χ⁻¹) s = completedLFunction χ (1-s) := by
  rw [reflectedFactor, mul_assoc, right_completed χ⁻¹ hs,
    hp.completedLFunction_one_sub]

theorem strip (hχ : χ ≠ 1) (hp : χ.IsPrimitive) {s : ℂ}
    (hz : completedLFunction χ s = 0) : 0 < s.re ∧ s.re < 1 := by
  refine ⟨?_, lt_of_not_ge fun hs =>
    completedLFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs hz⟩
  by_contra! hs
  have e := hp.completedLFunction_one_sub (1-s)
  rw [sub_sub_cancel, hz] at e
  have hn := completedLFunction_ne_zero_of_one_le_re χ⁻¹ (.inl (inv_ne_one.mpr hχ))
    (s := 1-s) (by simp; linarith)
  exact (mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast NeZero.ne N)))
    (rootNumber_ne_zero hp)) hn) e.symm

end
end Curvy.Twisted
