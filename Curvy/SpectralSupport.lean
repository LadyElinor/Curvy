module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Spectral bounds from consecutive returns

A window of `s.card` samples controls each grouped coefficient. The loss
depends on the separation of that mode from all its competitors. Applying
the same estimate to windows arbitrarily far out gives the pole bound.
-/

@[expose] public section
namespace Curvy.SpectralSupport
noncomputable section

open Finset

/-- Each distinct base occurs once. Its coefficient may be a signed sum. -/
def moment (s : Finset ℂ) (c : ℂ → ℂ) (m : ℕ) : ℂ :=
  ∑ z ∈ s, c z * z ^ m

/-- A shift followed by subtraction eliminates the base `b`. -/
private theorem eliminate (s : Finset ℂ) (c : ℂ → ℂ) (b : ℂ) (hb : b ∉ s) (m : ℕ) :
    moment s (fun z => c z * (z - b)) m =
      moment (insert b s) c (m+1) - b * moment (insert b s) c m := by
  unfold moment
  rw [sum_insert hb, sum_insert hb, mul_add, add_sub_add_comm, mul_sum, ← sum_sub_distrib]
  have h : c b * b ^ (m+1) - b * (c b * b ^ m) = 0 := by rw [pow_succ]; ring
  rw [h, zero_add]
  apply sum_congr rfl
  intro z _
  rw [pow_succ]
  ring

/-- Quantitative isolation, including the separation factors. -/
theorem window_bound {s : Finset ℂ} {c : ℂ → ℂ} {a : ℂ} (ha : a ∈ s)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (n : ℕ)
    (h : ∀ m, n ≤ m → m < n + s.card → ‖moment s c m‖ ≤ C * R ^ m) :
    ‖c a‖ * ‖a‖ ^ n * (∏ b ∈ s.erase a, ‖a - b‖) ≤
      C * R ^ n * ∏ b ∈ s.erase a, (R + ‖b‖) := by
  classical
  suffices aux : ∀ t : Finset ℂ, a ∉ t → ∀ (w : ℂ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ m, n ≤ m → m ≤ n + t.card → ‖moment (insert a t) w m‖ ≤ B * R ^ m) →
      ‖w a‖ * ‖a‖ ^ n * (∏ b ∈ t, ‖a - b‖) ≤
        B * R ^ n * ∏ b ∈ t, (R + ‖b‖) by
    apply aux _ (notMem_erase _ _) c C hC
    intro m hlo hhi
    rw [insert_erase ha]
    exact h m hlo (by have := card_erase_add_one ha; omega)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ w B _ hw
    simpa [moment, norm_mul, norm_pow] using hw n le_rfl (by simp)
  | @insert b t hb ih =>
    intro hat w B hB hw
    obtain ⟨hab, hat'⟩ : a ≠ b ∧ a ∉ t := by simpa using hat
    have hb' : b ∉ insert a t := by simp [hb, Ne.symm hab]
    rw [card_insert_of_notMem hb] at hw
    simp only [insert_comm a b] at hw
    have hstep (m : ℕ) (lo : n ≤ m) (hi : m ≤ n + t.card) :
        ‖moment (insert a t) (fun z => w z * (z-b)) m‖ ≤ B * (R + ‖b‖) * R ^ m := by
      rw [eliminate _ _ b hb']
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      refine (add_le_add (hw (m+1) (by omega) (by omega))
        (mul_le_mul_of_nonneg_left (hw m lo (by omega)) (norm_nonneg b))).trans ?_
      rw [pow_succ]
      exact le_of_eq (by ring)
    have bound := ih hat' _ _ (by positivity : 0 ≤ B * (R + ‖b‖)) hstep
    rw [prod_insert hb, prod_insert hb]
    rw [norm_mul] at bound
    convert bound using 1 <;> ring

/-- A bound valid at every positive return excludes nonzero grouped
coefficients outside the disk. The constant can depend on the packet. -/
theorem spectral_support {s : Finset ℂ} {c : ℂ → ℂ} {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) (h : ∀ m, 0 < m → ‖moment s c m‖ ≤ C * R ^ m)
    {a : ℂ} (ha : a ∈ s) (hc : c a ≠ 0) : ‖a‖ ≤ R := by
  by_contra! hbig
  let A := ‖c a‖ * ‖a‖ * ∏ b ∈ s.erase a, ‖a - b‖
  let B := C * R * ∏ b ∈ s.erase a, (R + ‖b‖)
  have hA : 0 < A := by
    apply mul_pos (mul_pos (norm_pos_iff.mpr hc) (hR.trans hbig))
    exact prod_pos fun b hb => norm_pos_iff.mpr (sub_ne_zero.mpr (mem_erase.mp hb).1.symm)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B / A) ((one_lt_div hR).mpr hbig)
  rw [div_pow, div_lt_div_iff₀ hA (pow_pos hR k)] at hk
  have he := window_bound ha hC hR.le (k+1) (c := c)
    (fun m lo _ => h m (by omega))
  apply hk.not_ge
  unfold A B
  rw [pow_succ, pow_succ] at he
  convert he using 1 <;> ring

/-- The second estimate uses the total absolute coefficient mass. -/
theorem first_return_bound {s : Finset ℂ} {c : ℂ → ℂ} {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) (h : ∀ m, 0 < m → ‖moment s c m‖ ≤ C * R ^ m) :
    ‖moment s c 1‖ ≤ (∑ a ∈ s, ‖c a‖) * R := by
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro a ha
  rw [norm_mul, pow_one]
  by_cases hc : c a = 0
  · simp [hc]
  exact mul_le_mul_of_nonneg_left (spectral_support hC hR h ha hc) (norm_nonneg _)

end
end Curvy.SpectralSupport
