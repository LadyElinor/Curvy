module

public import Curvy.PrimeWindow.Iteration
public import Curvy.ArithmeticWindows
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! # An exact determinant and factorial complement

For each prime power n = p^r take max(⌊N/n⌋−m,0) steps at p.
The lifted difference of 0 and 1 is a positive integer. Its product
over the rows is exactly the part of N! left after dividing by
lcm(1,…,⌊N/j⌋) for every j from 1 to m.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Finset ArithmeticFunction
noncomputable section

def jump (n : ℕ) := if IsPrimePow n then n.minFac else 1

theorem jump_pos (n : ℕ) : 0 < jump n := by
  unfold jump
  split
  · exact Nat.minFac_pos _
  · decide

theorem jump_log (n : ℕ) : Real.log (jump n) = vonMangoldt n := by
  rw [vonMangoldt_apply,jump]
  split <;> simp

theorem jump_lcm (n : ℕ) : jump (n+1) * n.lcmUpto = (n+1).lcmUpto := by
  have hj : 0 < (jump (n+1):ℝ) := by exact_mod_cast jump_pos _
  have hl : 0 < (n.lcmUpto:ℝ) := by exact_mod_cast Nat.lcmUpto_pos _
  have hl' : 0 < ((n+1).lcmUpto:ℝ) := by exact_mod_cast Nat.lcmUpto_pos _
  have he : (jump (n+1):ℝ) = (↑(n+1).lcmUpto:ℝ) / n.lcmUpto :=
    Real.log_injOn_pos hj (div_pos hl' hl) (by rw [jump_log,log_lcmUpto_ratio])
  exact_mod_cast (eq_div_iff hl.ne').mp he

def divisor (N m : ℕ) := ∏ n ∈ Ioc 0 N, jump n ^ (N/n-m)
def layers (N m : ℕ) := ∏ j ∈ Ioc 0 m, (N/j).lcmUpto

variable (N m : ℕ)

theorem divisor_pos : 0 < divisor N m :=
  prod_pos fun _ _ => pow_pos (jump_pos _) _

theorem layers_pos : 0 < layers N m := prod_pos fun _ _ => Nat.lcmUpto_pos _

abbrev Row (N : ℕ) := ↥(Ioc 0 N)

/-- Separate experiments at each prime power. Even when two rows share
a prime, their iteration counts may differ. -/
def experiment (S : Finset ℕ) (k u : ℕ → ℕ) : Matrix (↥S) (↥S) ℤ :=
  Matrix.diagonal fun i =>
    walk (jump i) (u i) (k i) 1 - walk (jump i) (u i) (k i) 0

theorem experiment_det (S : Finset ℕ) (k u : ℕ → ℕ) :
    (experiment S k u).det = ((∏ n ∈ S, jump n ^ k n : ℕ):ℤ) := by
  simp only [experiment,Matrix.det_diagonal,walk_sub,sub_zero,mul_one,Nat.cast_prod,Nat.cast_pow]
  exact prod_coe_sort S (fun n => (jump n : ℤ) ^ k n)

def auxiliary (u : ℕ → ℕ) : Matrix (Row N) (Row N) ℤ :=
  experiment (Ioc 0 N) (fun n => N/n-m) u

theorem auxiliary_det (u : ℕ → ℕ) : (auxiliary N m u).det = divisor N m :=
  experiment_det _ _ _

theorem divisor_log : Real.log (divisor N m) =
    ∑ n ∈ Ioc 0 N, vonMangoldt n * ((N/n-m:ℕ):ℝ) := by
  rw [divisor, Nat.cast_prod, Real.log_prod]
  · exact sum_congr rfl fun n _ => by rw [Nat.cast_pow, Real.log_pow,jump_log,mul_comm]
  · exact fun n _ => Nat.cast_ne_zero.mpr (pow_pos (jump_pos n) _).ne'

private theorem capped (n : ℕ) (hn : 0 < n) :
    (∑ j ∈ Ioc 0 m, if n ≤ N/j then vonMangoldt n else 0) =
      vonMangoldt n * (min m (N/n) : ℕ) := by
  have he : {j ∈ Ioc 0 m | n ≤ N/j} = Ioc 0 (min m (N/n)) := by
    ext j
    rw [mem_filter,mem_Ioc,mem_Ioc,le_min_iff,Nat.le_div_iff_mul_le hn]
    by_cases hj : 0 < j
    · rw [Nat.le_div_iff_mul_le hj,mul_comm n]
      tauto
    · simp [hj]
  rw [← sum_filter, he, sum_const, Nat.card_Ioc, Nat.sub_zero,nsmul_eq_mul,mul_comm]

theorem layers_log : Real.log (layers N m) =
    ∑ n ∈ Ioc 0 N, vonMangoldt n * (min m (N/n) : ℕ) := by
  rw [layers,Nat.cast_prod,Real.log_prod (fun j _ =>
    Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero _))]
  calc
    _ = ∑ j ∈ Ioc 0 m, ∑ n ∈ Ioc 0 N, if n ≤ N/j then vonMangoldt n else 0 := by
      apply sum_congr rfl
      intro j _
      rw [← Chebyshev.psi_eq_log_lcmUpto,Chebyshev.psi,Nat.floor_natCast,← sum_filter]
      congr 1
      ext n
      simp only [mem_filter,mem_Ioc]
      have := Nat.div_le_self N j
      omega
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun n hn => capped N m n (mem_Ioc.mp hn).1

private theorem factorial_log : Real.log (N.factorial:ℝ) =
    ∑ n ∈ Ioc 0 N, vonMangoldt n * ((N/n:ℕ):ℝ) := by
  rw [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le N),Nat.factorial_succ,Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity),ih,add_comm]
    rfl

theorem factorial_split : divisor N m * layers N m = N.factorial := by
  have hd : 0 < (divisor N m:ℝ) := by exact_mod_cast divisor_pos _ _
  have hl : 0 < (layers N m:ℝ) := by exact_mod_cast layers_pos _ _
  have hf : 0 < (N.factorial:ℝ) := by positivity
  have he : (divisor N m:ℝ) * layers N m = N.factorial := by
    apply Real.log_injOn_pos (mul_pos hd hl) hf
    rw [Real.log_mul hd.ne' hl.ne',divisor_log,layers_log,factorial_log,← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    rw [← mul_add,← Nat.cast_add, show N/n-m + min m (N/n) = N/n by omega]
  exact_mod_cast he

end
end Curvy.PrimeWindow
