module

public import Curvy.PrimeOrders.ZeroSlot

/-! # A shared pair of two-layer readings at weight zero

The first upper output may use any input killing the lower pair.
The second also kills the first upper output.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Periods

open Coefficients TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {s : O p} {w v : Input p}

def factor (s : O p) := max (‖(p:ℂ_[p])‖*B s ^ p) 1
def allowance (s : O p) := max 1 (‖(p:ℂ_[p])‖^2 * B s ^ (p+1))

theorem B_le (s : O p) : ‖D (inc p s)‖ ≤ B s := le_max_right _ _

theorem explicit_term (h : lowerZero s 1 w) :
    factor s * ‖D (inc p s) * atSlot 1 p w.2‖ ≤ allowance s := by
  have ht := (first_pair h).2
  rw [factor,norm_mul]
  rcases le_total (‖(p:ℂ_[p])‖*B s ^ p) 1 with he|he
  · rw [max_eq_right he] at ht ⊢
    rw [one_mul]
    exact ((mul_le_mul_of_nonneg_right ((B_le s).trans (B_pow s)) (norm_nonneg _)).trans
      ht).trans (le_max_left _ _)
  · rw [max_eq_left he] at ht ⊢
    rw [mul_comm ‖(p:ℂ_[p])‖] at ht
    have e := (mul_le_mul_iff_right₀ (pow_pos (B_pos s) p)).mp ht
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (B_le s) e (norm_nonneg _) (B_pos s).le)
      (zero_le_one.trans he)).trans ?_
    apply le_max_of_le_right
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem second_pair (h : lowerZero s 1 w) (hz : (next s w).fst = 0) :
    factor s * ‖(next s w).snd‖ ≤ allowance s := by
  have hf : 0 ≤ factor s := zero_le_one.trans (le_max_right _ _)
  rw [(next_eq s w).2]
  refine (mul_le_mul_of_nonneg_left (PadicComplex.isNonarchimedean p _ _) hf).trans ?_
  rw [mul_max_of_nonneg _ _ hf]
  refine max_le ?_ (explicit_term h)
  rcases le_total (‖(p:ℂ_[p])‖*B s ^ p) 1 with he|he
  · rw [factor,max_eq_right he,one_mul]
    exact (delta_kernel (((next_eq s w).1).symm.trans hz)).trans (le_max_left _ _)
  · rw [factor,max_eq_left he]
    exact (second_integral h hz he).trans (max_le_max le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (B_one s) (Nat.le_succ _)) (sq_nonneg _)))

theorem allowance_le {d : ℝ} (hd : d ≤ 0) (hb : ‖D (inc p s)‖ ≤ size p d) :
    allowance s ≤ size p (p * Frequencies.double p d) := by
  have h₀ : size p 0 = 1 := by simp [size]
  have hs : B s ≤ size p d := max_le (h₀.ge.trans (size_anti p hd)) hb
  have hn : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Frequencies.double,mul_min_of_nonneg _ _ hn.le,mul_zero,mul_div_cancel₀ _ hn.ne',
    size_min,h₀,size_add]
  apply max_le_max le_rfl
  have h₂ : size p 2 = ‖(p:ℂ_[p])‖ ^ 2 := by
    rw [← size_one,← half_sq p 2,show (2:ℝ)/2=1 by norm_num]
  rw [h₂,← Nat.cast_succ, size_mul_nat]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (B_pos s).le hs _) (sq_nonneg _)

/-- The normalized gain is at least min(0,(2+(p+1)d)/p). We state
the inequality on norms after clearing the weight 1/p. -/
theorem shared_double {d : ℝ} (hd : d ≤ 0) (hb : ‖D (inc p s)‖ ≤ size p d)
    (hw : lowerZero s 1 w) (hv : lowerZero s 1 v) (hu : (next s v).fst = 0) :
    peak (inc p s) 1 ^ p * ‖(next s w).fst‖ * ‖(next s v).snd‖ ≤
      size p (p * Frequencies.double p d) := by
  rw [peak_one]
  exact (mul_le_mul_of_nonneg_right (first_pair hw).1 (norm_nonneg _)).trans
    ((second_pair hv hu).trans (allowance_le hd hb))

/-- For the dyadic half-depth example the weighted norm product is at most one. -/
theorem dyadic_double {s : O 2} {w v : Input 2}
    (hb : ‖D (inc 2 s)‖ ≤ size 2 (-1/2))
    (hw : lowerZero s 1 w) (hv : lowerZero s 1 v) (hu : (next s v).fst = 0) :
    peak (inc 2 s) 1 ^ 2 * ‖(next s w).fst‖ * ‖(next s v).snd‖ ≤ 1 := by
  simpa [Frequencies.double,size,show min (0:ℝ) ((2+(2+1)*(-1/2))/2) = 0 by norm_num] using
    shared_double (by norm_num : (-1/2:ℝ) ≤ 0) hb hw hv hu

end Curvy.PrimeOrders.LocalX.Periods
end
