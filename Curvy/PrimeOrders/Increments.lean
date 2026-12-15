module

public import Curvy.PrimeOrders.Optimum
public import Curvy.PrimeOrders.Rates

/-! # Increments of the optimized mean

Each triangle accounts for three of twelve marks. The other two quarters
receive zero weight. We treat the quarter factors as arithmetic here.
The p-adic fibre calculation checks them independently.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.Isolated

open Real Filter Topology

def K := scale short + scale long
def slope := (K-1)/6
def mean (m : ℝ) := (value short m + value long m)/4

theorem mean_eq (m : ℝ) : mean m = (K*radius m-m)/6 := by
  unfold mean value K
  ring

theorem K_range : 1.6976758781 < K ∧ K < 1.6976758783 :=
  by unfold K; constructor <;> linarith [short_range.1,short_range.2,long_range.1,long_range.2]

theorem slope_range : 0.1162793130 < slope ∧ slope < 0.1162793131 := by
  unfold slope
  constructor <;> linarith [K_range.1,K_range.2]

theorem three : 0.30029208 < mean 3 ∧ mean 3 < 0.30029209 := by
  have hl : 2.828427124 < radius 3 := by
    nlinarith [radius_sq (m:=3) (by norm_num),radius_pos (m:=3) (by norm_num)]
  have hu : radius 3 < 2.828427125 := by nlinarith [radius_sq (m:=3) (by norm_num)]
  rw [mean_eq]
  constructor
  · linarith [mul_lt_mul_of_pos_left hl (show 0 < K by linarith [K_range.1]),K_range.1]
  · linarith [mul_lt_mul_of_pos_left hu (show 0 < K by linarith [K_range.1]),K_range.2]

theorem four : 0.429178400 < mean 4 ∧ mean 4 < 0.429178401 := by
  have hl : 3.8729833462 < radius 4 := by
    nlinarith [radius_sq (m:=4) (by norm_num),radius_pos (m:=4) (by norm_num)]
  have hu : radius 4 < 3.8729833463 := by nlinarith [radius_sq (m:=4) (by norm_num)]
  rw [mean_eq]
  constructor
  · linarith [mul_lt_mul_of_pos_left hl (show 0 < K by linarith [K_range.1]),K_range.1]
  · linarith [mul_lt_mul_of_pos_left hu (show 0 < K by linarith [K_range.1]),K_range.2]

theorem five : 0.552813216 < mean 5 ∧ mean 5 < 0.552813217 := by
  have hl : 4.8989794855 < radius 5 := by
    nlinarith [radius_sq (m:=5) (by norm_num),radius_pos (m:=5) (by norm_num)]
  have hu : radius 5 < 4.8989794856 := by nlinarith [radius_sq (m:=5) (by norm_num)]
  rw [mean_eq]
  constructor
  · linarith [mul_lt_mul_of_pos_left hl (show 0 < K by linarith [K_range.1]),K_range.1]
  · linarith [mul_lt_mul_of_pos_left hu (show 0 < K by linarith [K_range.1]),K_range.2]

theorem four_to_five :
    0.123634815 < mean 5 - mean 4 ∧ mean 5 - mean 4 < 0.123634817 := by
  constructor <;> linarith [four.1,four.2,five.1,five.2]

variable {m n : ℝ}

/-- The radius increases by more than the change of order. -/
theorem increment (hm : 3 ≤ m) (hn : m < n) :
    (n-m)*slope < mean n - mean m := by
  have h₁ := radius_sq hm
  have h₂ := radius_sq (hm.trans hn.le)
  have hl : radius m < m := by nlinarith
  have hr : radius m + (n-m) < radius n := by
    have h := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hn)
    nlinarith [radius_pos hm,radius_pos (hm.trans hn.le)]
  rw [mean_eq,mean_eq,slope]
  linarith [mul_lt_mul_of_pos_left hr (show 0 < K by linarith [K_range.1])]

theorem step (hm : 3 ≤ m) : slope < mean (m+1) - mean m := by
  simpa using increment hm (show m < m+1 by linarith)

theorem gap (hm : 3 ≤ m) : 0 < m-radius m ∧ m-radius m ≤ 1/m := by
  have hs := radius_sq hm
  have h : radius m < m := by nlinarith
  refine ⟨sub_pos.mpr h, (le_div_iff₀ (by linarith : 0 < m)).mpr ?_⟩
  nlinarith [mul_nonneg (radius_pos hm).le (sub_nonneg.mpr h.le)]

/-- The uniform slope is sharp even on integer orders. -/
theorem limiting :
    Tendsto (fun m : ℕ => mean ((m:ℝ)+1) - mean m) atTop (𝓝 slope) := by
  have h₀ : Tendsto (fun m : ℕ => (m:ℝ)-radius m) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝 0) by
        simp only [one_div]
        exact (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop) ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with m hm
      exact (gap (by exact_mod_cast hm : (3:ℝ) ≤ m)).1.le
    · filter_upwards [eventually_ge_atTop 3] with m hm
      exact (gap (by exact_mod_cast hm : (3:ℝ) ≤ m)).2
  have h₁ := h₀.comp (tendsto_add_atTop_nat 1)
  have h₂ := ((h₀.sub h₁).const_mul (K/6)).const_add slope
  simp only [sub_zero,mul_zero,add_zero] at h₂
  refine h₂.congr (fun m => ?_)
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,mean_eq,slope]
  ring

/-- Raise the former price by the improvement in the marginal rate.
The old rate is used only as a benchmark on the left side. -/
theorem dominates {p m : ℕ} (hp : 5 ≤ p) (hm : 3 ≤ m) :
    price p m + (slope-0.1162675)*((m-4:ℕ):ℝ) < mean m := by
  by_cases h : m = 3
  · subst m
    norm_num [price,not_lt.mpr hp]
    linarith [three.1]
  have hm' : 4 ≤ m := by omega
  simp only [price,not_lt.mpr hp,h,↓reduceIte,min_eq_right hm',Nat.cast_sub hm']
  push_cast
  rcases hm'.eq_or_lt with rfl|h'
  · norm_num
    linarith [four.1]
  · have h₁ := increment (by norm_num : (3:ℝ) ≤ 4) (by exact_mod_cast h' : (4:ℝ) < m)
    linarith [four.1]

/-- At an unmeasured site the derivative floor is min(0,m/4-1).
Its loss vanishes from the fourth order onwards. -/
theorem unmeasured (S : ℝ) {m : ℕ} (hm : 3 ≤ m) :
    gain S 0 (min 0 ((m:ℝ)/4-1)) 0 = if m = 3 then -1/8 else 0 := by
  rw [off S (min_le_left _ _)]
  split
  · subst m
    norm_num
  · have : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
    rw [min_eq_left (by linarith)]
    ring

end Curvy.PrimeOrders.Isolated
end
