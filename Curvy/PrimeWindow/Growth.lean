module

public import Curvy.PrimeWindow.Poles

/-! # A finite expansion at each argument and a crude growth bound

For logarithmic time t, the nth summand turns on at log n. Its exact
value there is zero. No prime number theorem is used in the tail bound.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open ArithmeticFunction Real Set
noncomputable section

def pulse (n : ℕ) (t : ℝ) :=
  if 2 ≤ n ∧ Real.log n < t then vonMangoldt n * (exp t/n-1) else 0

theorem pulse_meas (n : ℕ) : Measurable (pulse n) := by
  unfold pulse
  apply Measurable.ite _ (by fun_prop) measurable_const
  exact (MeasurableSet.const _).inter measurableSet_Ioi

theorem pulse_nonneg (n : ℕ) (t : ℝ) : 0 ≤ pulse n t := by
  unfold pulse
  split
  · next h =>
    have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact mul_nonneg vonMangoldt_nonneg
      (sub_nonneg.mpr ((one_le_div hn).mpr ((log_lt_iff_lt_exp hn).mp h.2).le))
  · exact le_rfl

theorem pulse_sum (t : ℝ) : HasSum (fun n => pulse n t) (weighted (exp t)) := by
  let S := Finset.Icc 2 ⌊exp t⌋₊
  have mem (n : ℕ) : n ∈ S ↔ 2 ≤ n ∧ (n:ℝ) ≤ exp t := by
    rw [Finset.mem_Icc, Nat.le_floor_iff (exp_pos t).le]
  have he : weighted (exp t) = ∑ n ∈ S, pulse n t := by
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨h,h'⟩ := (mem n).mp hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    rcases h'.eq_or_lt with e|lt
    · simp [pulse,← e,div_self hp.ne']
    · rw [pulse, ite_eq_left ⟨h,(log_lt_iff_lt_exp hp).mpr lt⟩]
  rw [he]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  apply ite_eq_right
  rintro ⟨h,h'⟩
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact hn ((mem _).mpr ⟨h,((log_lt_iff_lt_exp hp).mp h').le⟩)

theorem weighted_meas : Measurable (fun t => weighted (exp t)) := by
  simp_rw [← (pulse_sum _).tsum_eq]
  exact Measurable.tsum pulse_meas

theorem weighted_le (t : ℝ) : |weighted (exp t)| ≤ exp (2*t) := by
  have hp := (exp_pos t).le
  have h : 0 ≤ weighted (exp t) := by
    rw [← (pulse_sum t).tsum_eq]
    exact tsum_nonneg (fun n => pulse_nonneg n t)
  rw [abs_of_nonneg h,weighted,two_mul,exp_add]
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 2 ⌊exp t⌋₊, exp t := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hn,_⟩ := Finset.mem_Icc.mp hn
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
      calc
        _ ≤ vonMangoldt n * (exp t/n) :=
          mul_le_mul_of_nonneg_left (by linarith) vonMangoldt_nonneg
        _ ≤ n * (exp t/n) := mul_le_mul_of_nonneg_right
          (vonMangoldt_le_log.trans ((log_le_sub_one_of_pos hn').trans (by linarith))) (by positivity)
        _ = exp t := by field_simp
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc]
      apply mul_le_mul_of_nonneg_right _ hp
      exact le_trans (Nat.cast_le.mpr (by omega)) (Nat.floor_le hp)

theorem weighted_growth : Growth (fun t => weighted (exp t)) := by
  refine ⟨weighted_meas,fun t ht => (weighted_le _).trans ?_⟩
  linarith [exp_le_exp.mpr (by linarith : 2*t ≤ 3*t),exp_pos (3*t)]

theorem remainder_growth : Growth (fun t => remainder (exp t)) := by
  simp only [remainder, log_exp]
  refine ⟨(weighted_meas.sub (by fun_prop)).add (by fun_prop),?_⟩
  intro t ht
  have h := weighted_le t
  have he := exp_pos t
  have h₁ : exp t*t ≤ exp (2*t) := by
    rw [two_mul,exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp t]) he.le
  have h₂ := mul_le_mul_of_nonneg_right eulerMascheroniConstant_lt_two_thirds.le he.le
  have h₃ := mul_le_mul_of_nonneg_right one_half_lt_eulerMascheroniConstant.le he.le
  have h₄ := exp_le_exp.mpr (by linarith : t ≤ 3*t)
  have h₅ := exp_le_exp.mpr (by linarith : 2*t ≤ 3*t)
  rw [abs_le] at h ⊢
  constructor <;> linarith [mul_nonneg he.le ht]

end
end Curvy.PrimeWindow
