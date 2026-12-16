module

public import Curvy.PrimeWindow.Uniform

/-! # One integer sample for each square interval

Evaluate the signed sum at N = n³ and cap n. Its variation controls
the whole interval n² ≤ y ≤ (n+1)². This is a pointwise comparison,
before quantifying over windows or assuming an arithmetic estimate.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Real Filter
noncomputable section

def cube (n : ℕ) := layerError (n^3) n

theorem cube_eq (n : ℕ) :
    cube n = ∑ j ∈ Finset.Ioc 0 n, (Chebyshev.psi ((n:ℝ)^3/j) - (n:ℝ)^3/j) := by
  simp only [cube,layerError_eq,Nat.cast_pow]

theorem cube_sublinear {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, |cube n| ≤ δ * (n:ℝ)^3 := by
  obtain ⟨T,hT⟩ := uniform_region hδ
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop T]
    with n hn ht
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht' : T ≤ (n:ℝ)^2 := ht.trans (by nlinarith)
  have hl : T*n ≤ ((n^3:ℕ):ℝ) := by
    rw [Nat.cast_pow,pow_succ]
    exact mul_le_mul_of_nonneg_right ht' (by positivity)
  simpa only [cube,Nat.cast_pow] using hT (n^3) n hn hl

variable {n : ℕ} {y : ℝ}

private theorem cell_drift (hn : 0 < n) (hl : (n:ℝ)^2 ≤ y) (hu : y ≤ ((n:ℝ)+1)^2) :
    |layerError ⌊n*y⌋₊ n - cube n| ≤ 3*(n:ℝ)^2 * (5 + 4*log n) := by
  let N := ⌊n*y⌋₊
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by positivity
  have hy : 1 ≤ y := by nlinarith
  obtain ⟨hN,hN',_⟩ := cell_bounds hy hn (rfl : ⌊n*y⌋₊ = N)
  have hlow : n^3 ≤ N := Nat.le_floor (by
    rw [Nat.cast_pow,pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left hl hp.le)
  have hhigh : (N:ℝ) ≤ n * ((n:ℝ)+1)^2 := hN'.trans (mul_le_mul_of_nonneg_left hu hp.le)
  have hcount : (N:ℝ) - ↑(n^3:ℕ) ≤ 3 * (n:ℝ)^2 := by
    rw [Nat.cast_pow]
    nlinarith
  have hb : (N:ℝ) ≤ 4*(n:ℝ)^3 := by
    have he : ((n:ℝ)+1)^2 ≤ 4*(n:ℝ)^2 := by nlinarith
    exact hhigh.trans ((mul_le_mul_of_nonneg_left he hp.le).trans_eq (by ring))
  have hlog := log_le_log (by positivity : (0:ℝ) < N) hb
  rw [log_mul (by norm_num) (by positivity),log_pow] at hlog
  push_cast at hlog
  have ha : 2 + log n + log N ≤ 5 + 4*log n := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  exact (drift hn hlow).trans (mul_le_mul hcount ha
    (by linarith [log_natCast_nonneg n,log_natCast_nonneg N]) (by positivity))

/-- Both signs are controlled, so either end of a window may be clipped. -/
theorem cube_comparison (hn : 0 < n) (hl : (n:ℝ)^2 ≤ y) (hu : y ≤ ((n:ℝ)+1)^2) :
    |n * remainder y + cube n| ≤ 64 * (n:ℝ)^2 * (1 + log n) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hy : 1 ≤ y := by nlinarith
  have hy' : y ≤ 4*(n:ℝ)^2 := by nlinarith
  have h := layer_comparison hy hn rfl
  have h' := cell_drift hn hl hu
  have hp := log_natCast_nonneg n
  have hlo := mul_le_mul_of_nonneg_right (by nlinarith : (1:ℝ) ≤ (n:ℝ)^2) hp
  rw [abs_le] at h h' ⊢
  constructor <;> linarith [sq_nonneg (n:ℝ)]

/-- The fixed logarithmic loss fits into any positive power on a tail. -/
theorem cube_allowance {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 2 * (n:ℝ)^(a/2) + 64 * (1 + log n) ≤ (n:ℝ)^a := by
  have hp := half_pos ha
  have ht := (tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop (66 + 64/(a/2))]
    with n hn h
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 1 ≤ (n:ℝ)^(a/2) := one_le_rpow h1 hp.le
  have he : (n:ℝ)^a = (n:ℝ)^(a/2) * (n:ℝ)^(a/2) := by
    rw [← rpow_add (by positivity)]
    ring_nf
  have hl := log_le_rpow_div (Nat.cast_nonneg n) hp
  change 66 + 64/(a/2) ≤ (n:ℝ)^(a/2) at h
  rw [he]
  have hb := mul_le_mul_of_nonneg_right h (zero_le_one.trans h2)
  rw [add_mul,div_mul_eq_mul_div,mul_div_assoc (64:ℝ)] at hb
  linarith

end
end Curvy.PrimeWindow
