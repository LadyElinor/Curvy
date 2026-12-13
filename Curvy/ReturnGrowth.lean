module

public import Curvy.WindowTrace

/-! # Exponential growth and sparse observations of finite traces

All rate statements are about one fixed sequence. Constants and starting
times may depend on the sequence and the comparison rate. -/

@[expose] public section
namespace Curvy.SpectralSupport
open Finset Filter
noncomputable section

/-- An eventual bound for each strictly larger exponential base. -/
def RateAtMost (u : ℕ → ℂ) (R : ℝ) : Prop :=
  ∀ r : ℝ, R < r → ∀ᶠ n : ℕ in atTop, ‖u n‖ ≤ r ^ n

/-- The term at zero has no effect on the limsup. -/
def roots (u : ℕ → ℂ) (n : ℕ) : ℝ := ‖u n‖ ^ (n : ℝ)⁻¹

variable {u v : ℕ → ℂ} {R r C : ℝ}

theorem root_le_iff {n : ℕ} (hn : 0 < n) (hr : 0 ≤ r) :
    roots u n ≤ r ↔ ‖u n‖ ≤ r ^ n := by
  constructor
  · intro h
    have he := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) h n
    rwa [Real.rpow_inv_natCast_pow (norm_nonneg _) hn.ne'] at he
  · intro h
    exact (Real.rpow_le_rpow (norm_nonneg _) h (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq
      (Real.pow_rpow_inv_natCast hr hn.ne')

/-- Real-valued limsup needs an upper bound to avoid the default value
of the infimum of the empty set. -/
theorem rate_iff_limsup (hR : 0 ≤ R) (hb : IsBoundedUnder (· ≤ ·) atTop (roots u)) :
    RateAtMost u R ↔ limsup (roots u) atTop ≤ R := by
  have hc : IsCoboundedUnder (· ≤ ·) atTop (roots u) :=
    isCoboundedUnder_le_of_le _ (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  rw [limsup_le_iff' hc hb]
  constructor
  · intro h r hr
    filter_upwards [h r hr, eventually_gt_atTop 0] with n he hn
    exact (root_le_iff hn (hR.trans hr.le)).mpr he
  · intro h r hr
    filter_upwards [h r hr, eventually_gt_atTop 0] with n he hn
    exact (root_le_iff hn (hR.trans hr.le)).mp he

theorem RateAtMost.roots_bounded (h : RateAtMost u R) (hR : 0 ≤ R) :
    IsBoundedUnder (· ≤ ·) atTop (roots u) := by
  apply isBoundedUnder_of_eventually_le (a := R+1)
  filter_upwards [h (R+1) (by linarith), eventually_gt_atTop 0] with n he hn
  exact (root_le_iff hn (by linarith : 0 ≤ R+1)).mpr he

/-- Absorb any fixed constant in the strict slack between two bases. -/
theorem absorb_constant (C : ℝ) (hR : 0 < R) (hr : R < r) :
    ∀ᶠ n : ℕ in atTop, C * R ^ n ≤ r ^ n := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    ((one_lt_div hR).mpr hr)).eventually (eventually_ge_atTop C)] with n hn
  rwa [div_pow, le_div_iff₀ (pow_pos hR n)] at hn

theorem rate_of_bound (hR : 0 < R)
    (h : ∀ᶠ n : ℕ in atTop, ‖u n‖ ≤ C * R ^ n) : RateAtMost u R := by
  intro r hr
  filter_upwards [h, absorb_constant C hR hr] with n hn h'
  exact hn.trans h'

theorem rate_of_polynomial (k : ℕ) (C : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, ‖u n‖ ≤ C * (n : ℝ)^k) : RateAtMost u 1 := by
  intro r hr
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k hr).const_mul C
  filter_upwards [h, ht.eventually (gt_mem_nhds (by simp : C * 0 < 1))] with n hn h'
  rw [← mul_div_assoc, div_lt_one (pow_pos (zero_lt_one.trans hr) n)] at h'
  exact hn.trans h'.le

/-- A bounded perturbation does not affect a rate bound at or above one. -/
theorem RateAtMost.of_bounded_error (h : RateAtMost u R) (hR : 1 ≤ R)
    (err : ∀ n, ‖v n - u n‖ ≤ C) : RateAtMost v R := by
  intro r hr
  obtain ⟨q, hq, hqr⟩ := exists_between hr
  have hq1 := hR.trans hq.le
  filter_upwards [h q hq, absorb_constant (|C|+1) (zero_lt_one.trans_le hq1) hqr] with n hn hb
  calc
    ‖v n‖ ≤ ‖v n - u n‖ + ‖u n‖ := norm_le_norm_sub_add _ _
    _ ≤ |C| * q ^ n + q ^ n := add_le_add
      ((err n).trans ((le_abs_self C).trans (le_mul_of_one_le_right
        (abs_nonneg _) (one_le_pow₀ hq1)))) hn
    _ ≤ r ^ n := by simpa [add_mul] using hb

variable {s : Finset ℂ} {c : ℂ → ℂ} {a : ℂ}

/-- If a surviving mode lies outside the test disk, every sufficiently
late block of this length contains a violation, even with a fixed prefactor. -/
theorem spike_in_every_late_block (ha : a ∈ s) (hc : c a ≠ 0) (hr : 0 < r)
    (hout : r < ‖a‖) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∃ m, n ≤ m ∧ m < n + s.card ∧ C * r ^ m < ‖moment s c m‖ := by
  let A := ‖c a‖ * ∏ b ∈ s.erase a, ‖a-b‖
  let B := C * ∏ b ∈ s.erase a, (r + ‖b‖)
  have hA : 0 < A :=
    mul_pos (norm_pos_iff.mpr hc)
      (prod_pos fun b hb => norm_pos_iff.mpr (sub_ne_zero.mpr (mem_erase.mp hb).1.symm))
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    ((one_lt_div hr).mpr hout)).eventually (eventually_gt_atTop (B/A))] with n hn
  rw [div_pow, div_lt_div_iff₀ hA (pow_pos hr n)] at hn
  by_contra! h
  have he := window_bound ha hC hr.le n h
  apply hn.not_ge
  unfold A B
  convert he using 1 <;> ring

/-- Arbitrarily late good blocks suffice. No bound on the gaps between
those blocks is needed. -/
theorem support_of_blocks (ha : a ∈ s) (hc : c a ≠ 0) (hr : 0 < r)
    (blocks : ∃ᶠ n : ℕ in atTop, ∀ m, n ≤ m → m < n + s.card →
      ‖moment s c m‖ ≤ r ^ m) : ‖a‖ ≤ r := by
  by_contra! hout
  obtain ⟨_, hb, m, lo, hi, hbad⟩ :=
    (blocks.and_eventually (spike_in_every_late_block ha hc hr hout zero_le_one)).exists
  rw [one_mul] at hbad
  exact hbad.not_ge (hb m lo hi)

theorem moment_rate_iff (hR : 0 < R) :
    RateAtMost (moment s c) R ↔ ∀ a ∈ s, c a ≠ 0 → ‖a‖ ≤ R := by
  constructor
  · intro h a ha hc
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    obtain ⟨M,hM⟩ := eventually_atTop.mp (h r hr)
    exact support_of_blocks ha hc (hR.trans hr) ((eventually_ge_atTop M).mono
      (fun _ hn m lo _ => hM m (hn.trans lo))).frequently
  · intro h
    apply rate_of_bound (C := ∑ a ∈ s, ‖c a‖) hR
    refine Eventually.of_forall fun n => (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro a ha
    by_cases h0 : c a = 0
    · simp [h0]
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h a ha h0) n)
      (norm_nonneg _)

/-- Finite expansions always give bounded roots, even in the presence of
zero coefficients, zero bases or the empty set. -/
theorem moment_roots_bounded (s : Finset ℂ) (c : ℂ → ℂ) :
    IsBoundedUnder (· ≤ ·) atTop (roots (moment s c)) := by
  let R := 1 + ∑ a ∈ s, ‖a‖
  have hR : 0 < R := by unfold R; positivity
  apply RateAtMost.roots_bounded _ hR.le
  apply (moment_rate_iff hR).mpr
  intro a ha _
  exact (single_le_sum (f := fun z : ℂ => ‖z‖) (fun _ _ => norm_nonneg _) ha).trans
    (le_add_of_nonneg_left zero_le_one)

end
end Curvy.SpectralSupport
