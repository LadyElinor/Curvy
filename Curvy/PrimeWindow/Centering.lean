module

public import Curvy.PrimeWindow.Adjacent
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Algebra.Order.Floor.Semifield

/-! # Centering the LCM layers

The smooth contribution of the first m layers is N times the mth
harmonic number. The centered term is an exact finite sum of signed
Chebyshev errors. Its drift is bounded in both directions by the
adjacent-cell law.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Finset Real
noncomputable section

def layerError (N m : ℕ) := log (layers N m) - N * (harmonic m:ℝ)
def harmonicError (m : ℕ) := (harmonic m:ℝ) - log m - eulerMascheroniConstant
def factorialError (N : ℕ) := log (N.factorial:ℝ) - N * log N + N

theorem harmonic_sum (m : ℕ) :
    (harmonic m:ℝ) = ∑ j ∈ Ioc 0 m, (j:ℝ)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ,sum_Ioc_succ_top (Nat.zero_le m)]
    push_cast
    rw [ih]

theorem layerError_eq (N m : ℕ) :
    layerError N m = ∑ j ∈ Ioc 0 m, (Chebyshev.psi ((N:ℝ)/j) - (N:ℝ)/j) := by
  rw [layerError,layers,Nat.cast_prod,log_prod (fun j _ =>
    Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero _)),harmonic_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [Chebyshev.psi_eq_psi_coe_floor,Nat.floor_div_natCast,Nat.floor_natCast,
    Chebyshev.psi_eq_log_lcmUpto,div_eq_mul_inv]

theorem layerError_succ (N m : ℕ) :
    layerError (N+1) m - layerError N m = log (incoming (N+1) m) - (harmonic m:ℝ) := by
  have h := (incoming_bounds (N+1) m (Nat.succ_pos N)).1
  have h' := layers_pos N m
  rw [layerError,layerError,layers_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),
    Nat.cast_succ]
  ring

variable {m N : ℕ}

/-- Bounds for the increase of log over one integer step. -/
private theorem log_step (h : 0 < N) :
    let t := log ((N:ℝ)+1) - log N
    N*t ≤ 1 ∧ 1 ≤ ((N:ℝ)+1)*t := by
  have hp : (0:ℝ) < N := by exact_mod_cast h
  have hp' : (0:ℝ) < N+1 := by positivity
  have hl := one_sub_inv_le_log_of_pos (div_pos hp' hp)
  have hu := log_le_sub_one_of_pos (div_pos hp' hp)
  rw [log_div hp'.ne' hp.ne',inv_div] at hl
  rw [log_div hp'.ne' hp.ne'] at hu
  dsimp only
  have h₁ := mul_le_mul_of_nonneg_left hu hp.le
  have h₂ := mul_le_mul_of_nonneg_left hl hp'.le
  rw [mul_sub _ _ (1:ℝ),mul_div_cancel₀ _ hp.ne'] at h₁
  rw [mul_sub,mul_div_cancel₀ _ hp'.ne'] at h₂
  constructor <;> linarith

theorem harmonic_error (hm : 0 < m) :
    0 ≤ harmonicError m ∧ harmonicError m ≤ 1/(m:ℝ) := by
  have hl := eulerMascheroniConstant_lt_eulerMascheroniSeq' m
  have hu := eulerMascheroniSeq_lt_eulerMascheroniConstant m
  rw [eulerMascheroniSeq',ite_eq_right hm.ne'] at hl
  rw [eulerMascheroniSeq] at hu
  unfold harmonicError
  refine ⟨by linarith,?_⟩
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hp]
  nlinarith [mul_lt_mul_of_pos_left hu hp, (log_step hm).1]

theorem harmonic_bounds (hm : 0 < m) :
    0 ≤ (harmonic m:ℝ) ∧ (harmonic m:ℝ) ≤ 2 + log m := by
  have h := harmonic_error hm
  unfold harmonicError at h
  have ht : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he : 1/(m:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : (0:ℝ) < m)).mpr (by linarith)
  constructor <;> linarith [log_natCast_nonneg m,one_half_lt_eulerMascheroniConstant,
    eulerMascheroniConstant_lt_two_thirds]

/-- A logarithmic remainder with no appeal to asymptotic Stirling estimates. -/
theorem factorial_error (h : 0 < N) :
    1 ≤ factorialError N ∧ factorialError N ≤ 1 + log N := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · simp [he,factorialError]
    obtain ⟨hl,hu⟩ := ih (Nat.pos_of_ne_zero he)
    have hstep : factorialError (n+1) =
        factorialError n + 1 - n * (log ((n:ℝ)+1) - log n) := by
      unfold factorialError
      rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_succ]
      ring
    obtain ⟨ha,hb⟩ := log_step (Nat.pos_of_ne_zero he)
    rw [hstep,Nat.cast_succ]
    constructor <;> linarith

theorem drift {L : ℕ} (hm : 0 < m) (h : L ≤ N) :
    |layerError N m - layerError L m| ≤
      ((N:ℝ)-L) * (2 + log m + log N) := by
  let B := 2 + log m + log N
  suffices ∀ n : ℕ, L ≤ n → n ≤ N →
      |layerError n m - layerError L m| ≤ ((n:ℝ)-L)*B from this N h le_rfl
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    intro htop
    obtain ⟨hl,hu⟩ := incoming_bounds (n+1) m (Nat.succ_pos n)
    have hi := log_le_log (show (0:ℝ) < incoming (n+1) m by positivity)
      (Nat.cast_le.mpr (hu.trans htop) : (incoming (n+1) m:ℝ) ≤ N)
    have ht : |layerError (n+1) m - layerError n m| ≤ B := by
      rw [layerError_succ,abs_le]
      unfold B
      have := harmonic_bounds hm
      constructor <;> linarith [log_natCast_nonneg m,log_natCast_nonneg N,
        log_natCast_nonneg (incoming (n+1) m)]
    rw [Nat.cast_succ,← sub_add_sub_cancel (layerError (n+1) m) (layerError n m)
      (layerError L m)]
    exact (abs_add_le _ _).trans ((add_le_add ht (ih (by omega))).trans_eq (by ring))

end
end Curvy.PrimeWindow
