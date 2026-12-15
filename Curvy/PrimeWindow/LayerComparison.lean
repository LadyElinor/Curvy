module

public import Curvy.PrimeWindow.Centering
public import Curvy.PrimeWindow.Grid

/-! # Comparing signed layers at every denominator

Write N = floor(m y). The endpoint term retains the difference between
the actual argument and N/m, including at the clipped first grid cell.
The estimate works for every positive integer m. This lets us change m
between the prime number theorem argument and the square samples.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Real
noncomputable section

def endpoint (m N : ℕ) (y : ℝ) :=
  m * mainTerm y - N * mainTerm 1 - N * (log N - log m)

def floorLoss (m : ℕ) (y : ℝ) :=
  m * weighted y - log (divisor ⌊m*y⌋₊ m)

variable {y : ℝ} {m N : ℕ}

theorem cell_bounds (hy : 1 ≤ y) (hm : 0 < m) (hN : ⌊m*y⌋₊ = N) :
    0 < N ∧ (N:ℝ) ≤ m*y ∧ m*y < (N:ℝ)+1 := by
  subst N
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ht := one_le_mul_of_one_le_of_one_le hp hy
  exact ⟨Nat.le_floor (by simpa using ht : ((1:ℕ):ℝ) ≤ m*y),
    Nat.floor_le (by linarith),Nat.lt_floor_add_one _⟩

theorem endpoint_eq (hy : 1 ≤ y) (hm : 0 < m) (hN : ⌊m*y⌋₊ = N) :
    endpoint m N y = (m*y-N)*(log y-1-eulerMascheroniConstant) +
      N*log (m*y/N) := by
  have hn := (cell_bounds hy hm hN).1
  have h0 : 0 < y := by linarith
  rw [endpoint,log_div (by positivity) (by positivity),log_mul (by positivity) h0.ne']
  simp only [mainTerm,log_one]
  ring

theorem endpoint_bounds (hy : 1 ≤ y) (hm : 0 < m) (hN : ⌊m*y⌋₊ = N) :
    -2 ≤ endpoint m N y ∧ endpoint m N y ≤ log y := by
  obtain ⟨hn,hl,hu⟩ := cell_bounds hy hm hN
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have he := (one_le_div hp).mpr hl
  have h₁ := mul_nonneg hp.le (log_nonneg he)
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (zero_lt_one.trans_le he)) hp.le
  rw [mul_sub,mul_div_cancel₀ _ hp.ne',mul_one] at h₂
  have h₃ : 0 ≤ m*y-N := by linarith
  have h₄ : m*y-N ≤ 1 := by linarith
  have h₅ := log_nonneg hy
  rw [endpoint_eq hy hm hN]
  constructor
  · have h := mul_le_mul_of_nonneg_left
      (show (-2:ℝ) ≤ log y-1-eulerMascheroniConstant by
        linarith [eulerMascheroniConstant_lt_two_thirds]) h₃
    linarith
  · have h := mul_le_mul_of_nonneg_right h₄ h₅
    have h' := mul_nonneg h₃ (by linarith [one_half_lt_eulerMascheroniConstant] :
      0 ≤ eulerMascheroniConstant)
    linarith

/-- The four corrections are kept separate so their signs are visible. -/
theorem balance (m : ℕ) (y : ℝ) (hN : ⌊m*y⌋₊ = N) :
    m * remainder y + layerError N m =
      floorLoss m y + factorialError N - N*harmonicError m - endpoint m N y := by
  have hd := divisor_pos N m
  have hl := layers_pos N m
  have he : log (N.factorial:ℝ) = log (divisor N m) + log (layers N m) := by
    rw [← factorial_split N m,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  unfold remainder layerError floorLoss factorialError harmonicError endpoint mainTerm
  rw [hN,he,log_one]
  ring

theorem losses (hy : 1 ≤ y) (hm : 0 < m) (hN : ⌊m*y⌋₊ = N) :
    (0 ≤ floorLoss m y ∧ floorLoss m y ≤ Chebyshev.psi y) ∧
    (1 ≤ factorialError N ∧ factorialError N ≤ 1 + log N) ∧
    (0 ≤ N*harmonicError m ∧ N*harmonicError m ≤ y) ∧
    (-2 ≤ endpoint m N y ∧ endpoint m N y ≤ log y) := by
  obtain ⟨hn,hl,_⟩ := cell_bounds hy hm hN
  obtain ⟨ha,hb⟩ := rounding hy hm
  obtain ⟨hc,hd⟩ := harmonic_error hm
  refine ⟨by unfold floorLoss; constructor <;> linarith,factorial_error hn,
    ⟨mul_nonneg (Nat.cast_nonneg _) hc,?_⟩,endpoint_bounds hy hm hN⟩
  apply (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg N)).trans
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : (0:ℝ) < m),mul_comm y]
  exact hl

/-- Uniform in the denominator. In particular, fixing m first costs
only a constant times 1/m in the relative error as y tends to infinity. -/
theorem layer_comparison (hy : 1 ≤ y) (hm : 0 < m) (hN : ⌊m*y⌋₊ = N) :
    |m * remainder y + layerError N m| ≤ 12*y + log m := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩,⟨he,hf⟩,⟨hg,hh⟩⟩ := losses hy hm hN
  obtain ⟨hn,hl,_⟩ := cell_bounds hy hm hN
  have h0 : 0 < y := by linarith
  have hu := log_le_log (by positivity : (0:ℝ) < N) hl
  rw [log_mul (by positivity) h0.ne'] at hu
  have hψ : Chebyshev.psi y ≤ 7*y := (Chebyshev.psi_le_const_mul_self h0.le).trans
    (mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos (by norm_num :
      (0:ℝ) < 4)]) h0.le)
  rw [balance _ _ hN,abs_le]
  constructor <;> linarith [log_le_sub_one_of_pos h0, log_natCast_nonneg m]

theorem sample_comparison {Y Z : ℝ} (hY : 1 ≤ Y) (hz : Y ≤ Z) (hm : 0 < m)
    (h : N ∈ Finset.Icc ⌊m*Y⌋₊ ⌊m*Z⌋₊) :
    |m * remainder (sample Y m N) + layerError N m| ≤ 12 * sample Y m N + log m :=
  layer_comparison (hY.trans (sample_cell hY hz hm h).1.1) hm (sample_cell hY hz hm h).2

end
end Curvy.PrimeWindow
