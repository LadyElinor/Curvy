module

public import Curvy.PrimeWindow.Factorial
public import Curvy.PrimeWindow.Criterion
import Mathlib.Algebra.Order.Floor.Semifield

/-! # The cost of replacing real weights by integer iteration counts

The floor loses at most one log p per prime power. Chebyshev's elementary
estimate makes this at most a constant times √y after division by m ≥ √y.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Finset ArithmeticFunction Real
noncomputable section

variable {y : ℝ} {m n : ℕ}

private theorem rounded_rows (hy : 1 ≤ y) (hm : 0 < m) :
    Real.log (divisor ⌊m*y⌋₊ m) =
      ∑ n ∈ Icc 2 ⌊y⌋₊, vonMangoldt n * ((⌊m*y/n⌋₊-m:ℕ):ℝ) := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h0 : 0 ≤ y := by linarith
  simp only [divisor_log,Nat.floor_div_natCast]
  symm
  apply sum_subset
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    exact mem_Ioc.mpr ⟨by omega,hu.trans (Nat.floor_mono (le_mul_of_one_le_left h0 h1))⟩
  · intro n hn hout
    obtain ⟨hl,_⟩ := mem_Ioc.mp hn
    by_cases h : n = 1
    · simp [h]
    have hn' : ⌊y⌋₊ < n := by rw [mem_Icc] at hout; omega
    have hn0 : (0:ℝ) < n := by exact_mod_cast hl
    have he : ⌊m*y⌋₊/n ≤ m := by
      rw [← Nat.floor_div_natCast]
      exact Nat.floor_le_of_le ((div_le_iff₀ hn0).mpr
        (mul_le_mul_of_nonneg_left ((Nat.floor_lt h0).mp hn').le (by positivity)))
    rw [Nat.sub_eq_zero_of_le he,Nat.cast_zero,mul_zero]

private theorem row_cost (hy : 1 ≤ y) (hn : n ∈ Icc 2 ⌊y⌋₊) (m : ℕ) :
    let a := vonMangoldt n * ((⌊m*y/n⌋₊-m:ℕ):ℝ)
    let b := m * (vonMangoldt n * (y/n-1))
    a ≤ b ∧ b ≤ a + vonMangoldt n := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hle := (Nat.le_floor_iff (by linarith : 0 ≤ y)).mp hu
  have hm : (m:ℝ) ≤ m*y/n := (le_div_iff₀ hn0).mpr
    (mul_le_mul_of_nonneg_left hle (by positivity))
  dsimp only
  rw [Nat.cast_sub (Nat.le_floor hm)]
  have h₁ := Nat.floor_le ((Nat.cast_nonneg m).trans hm)
  have h₂ := Nat.lt_floor_add_one ((m:ℝ)*y/n)
  have hp : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  have he : (m:ℝ)*(vonMangoldt n*(y/n-1)) = vonMangoldt n*(m*y/n-m) := by ring
  rw [he]
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) hp
  · linarith [mul_le_mul_of_nonneg_left h₂.le hp]

/-- A uniform two-sided estimate, also at integer and prime-power endpoints. -/
theorem rounding (hy : 1 ≤ y) (hm : 0 < m) :
    Real.log (divisor ⌊m*y⌋₊ m) ≤ m * weighted y ∧
    m * weighted y ≤ Real.log (divisor ⌊m*y⌋₊ m) + Chebyshev.psi y := by
  rw [rounded_rows hy hm,weighted,Finset.mul_sum]
  constructor
  · exact sum_le_sum fun _ hn => (row_cost hy hn m).1
  · refine (sum_le_sum fun _ hn => (row_cost hy hn m).2).trans ?_
    rw [sum_add_distrib]
    exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
      (fun n hn => mem_Ioc.mpr ⟨by have := (mem_Icc.mp hn).1; omega,(mem_Icc.mp hn).2⟩)
      (fun _ _ _ => vonMangoldt_nonneg))

def steps (y : ℝ) := ⌈√y⌉₊
def size (y : ℝ) := ⌊steps y * y⌋₊
def mainTerm (y : ℝ) := y * Real.log y - (1 + eulerMascheroniConstant) * y
def scaled (m : ℕ) (y : ℝ) := Real.log (divisor ⌊m*y⌋₊ m) / m - mainTerm y
def excess (y : ℝ) := scaled (steps y) y

theorem steps_pos (hy : 1 ≤ y) : 0 < steps y :=
  Nat.ceil_pos.mpr (sqrt_pos.mpr (by linarith))

theorem scaled_comparison (hy : 1 ≤ y) (hs : √y ≤ m) :
    scaled m y ≤ remainder y ∧ remainder y ≤ scaled m y + (Real.log 4 + 4) * √y := by
  have h0 : 0 ≤ y := by linarith
  have hm' : (0:ℝ) < m := (sqrt_pos.mpr (by linarith : 0 < y)).trans_le hs
  have hm : 0 < m := by exact_mod_cast hm'
  obtain ⟨h₁,h₂⟩ := rounding hy hm
  have hψ : Chebyshev.psi y ≤ (Real.log 4 + 4) * √y * m := by
    apply (Chebyshev.psi_le_const_mul_self h0).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_self_sqrt h0).symm.le.trans
      (mul_le_mul_of_nonneg_left hs (sqrt_nonneg y))
  unfold scaled mainTerm remainder
  have h₃ : weighted y - (Real.log 4 + 4) * √y ≤
      Real.log (divisor ⌊m*y⌋₊ m) / m :=
    (le_div_iff₀ hm').mpr (by linarith)
  constructor <;> linarith [(div_le_iff₀ hm').mpr (h₁.trans_eq (mul_comm _ _))]

theorem comparison (hy : 1 ≤ y) :
    excess y ≤ remainder y ∧ remainder y ≤ excess y + (Real.log 4 + 4) * √y :=
  scaled_comparison hy (Nat.le_ceil _)

end
end Curvy.PrimeWindow
