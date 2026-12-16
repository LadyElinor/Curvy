module

public import Curvy.Jet.Mean

/-! # A large jump modulo one between consecutive arithmetic derivatives

Write f(n) = n'/n. If every consecutive jump were small modulo one,
the odd numbers near 3u and 9u would inherit phases f(u)+1/3 and
f(u)+2/3. Summing over the odd u and doubling the cutoff ten times
contradicts the factorial bound. All constants below are rational.
-/

@[expose] public section
noncomputable section
namespace Curvy.JetContent
open Finset
open scoped Classical

def closeMod (x y r : ℝ) : Prop := ∃ z : ℤ, |x - y - z| ≤ r
def quiet (n : ℕ) := closeMod (rate (n+1)) (rate n) (1/1000)

private theorem symmetric {x y r : ℝ} (h : closeMod x y r) : closeMod y x r := by
  obtain ⟨z,hz⟩ := h
  refine ⟨-z, ?_⟩
  rw [Int.cast_neg, show y-x- -↑z = -(x-y-↑z) by ring, abs_neg]
  exact hz

private theorem walk {a b : ℕ} (hle : a ≤ b) (h : ∀ m, a ≤ m → m < b → quiet m) :
    closeMod (rate b) (rate a) (((b : ℝ)-a)/1000) := by
  induction b, hle using Nat.le_induction with
  | base => exact ⟨0, by simp⟩
  | succ b hab ih =>
    obtain ⟨z,hz⟩ := ih (fun m h1 h2 => h m h1 (by omega))
    obtain ⟨w,hw⟩ := h b hab (by omega)
    refine ⟨w+z, ?_⟩
    rw [Int.cast_add, Nat.cast_succ]
    rw [abs_le] at hz hw ⊢
    constructor <;> linarith

private theorem nearby {L U a b : ℕ} (h : ∀ n, L ≤ n → n ≤ U → quiet n)
    (ha : L ≤ a) (hb : L ≤ b) (ha' : a ≤ U) (hb' : b ≤ U)
    (hab : a ≤ b+8) (hba : b ≤ a+8) :
    closeMod (rate b) (rate a) (1/125) := by
  wlog he : a ≤ b generalizing a b
  · exact symmetric (this hb ha hb' ha' hba hab (by omega))
  obtain ⟨z,hz⟩ := walk he (fun m h1 h2 => h m (by omega) (by omega))
  refine ⟨z, hz.trans ?_⟩
  have : (b : ℝ) ≤ a+8 := by exact_mod_cast hba
  linarith

private theorem lower {u v : ℝ} (hu : 0 ≤ u) (hv : v < 124/125)
    (h : closeMod u v (1/125)) : v - 1/125 ≤ u := by
  obtain ⟨z,hz⟩ := h
  have h0 : 0 ≤ z := by
    by_contra! hn
    have hh : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    linarith [(abs_le.mp hz).2]
  linarith [(abs_le.mp hz).1, show (0 : ℝ) ≤ z by exact_mod_cast h0]

/-- Three well-separated phases have positive total even after wrapping. -/
theorem three_phases {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : closeMod y (x+1/3) (1/125)) (hb : closeMod z (x+2/3) (1/125)) :
    39/40 ≤ x+y+z := by
  rcases lt_or_ge (x+2/3) (124/125) with h|h
  · linarith [lower hy (by linarith : x+1/3 < 124/125) ha, lower hz h hb]
  rcases lt_or_ge (x+1/3) (124/125) with g|g
  · linarith [lower hy g ha]
  rcases lt_or_ge x (124/125) with f|f
  · have hw : closeMod z (x+2/3-1) (1/125) := by
      obtain ⟨k,hk⟩ := hb
      refine ⟨k+1, ?_⟩
      rw [Int.cast_add, Int.cast_one, show z-(x+2/3-1)-(↑k+1) = z-(x+2/3)-↑k by ring]
      exact hk
    linarith [lower hz (by linarith : x+2/3-1 < 124/125) hw]
  · linarith

private theorem odd_block {i j k : ℕ}
    (h3 : ∀ n, 6*i ≤ n → n ≤ 6*i+5 → quiet n)
    (h9 : ∀ n, 18*i ≤ n → n ≤ 18*i+17 → quiet n)
    (hj : j < 3) (hk : k < 9) :
    39/40 ≤ rate (2*i+1) + rate (2*(3*i+j)+1) + rate (2*(9*i+k)+1) := by
  have a := nearby (a := 3*(2*i+1)) (b := 2*(3*i+j)+1) h3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b := nearby (a := 9*(2*i+1)) (b := 2*(9*i+k)+1) h9
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h3 : rate 3 = 1/3 := by rw [rate_prime Nat.prime_three]; norm_num
  have h9 : rate 9 = 2/3 := by
    rw [show 9 = 3*3 by decide, rate_mul (by decide) (by decide), h3]
    norm_num
  rw [rate_mul (by decide) (by omega), h3, add_comm (1/3 : ℝ)] at a
  rw [rate_mul (by decide) (by omega), h9, add_comm (2/3 : ℝ)] at b
  exact three_phases (rate_nonneg _) (rate_nonneg _) (rate_nonneg _) a b

private theorem block_average (x : ℝ) (y z : ℕ → ℝ)
    (h : ∀ j < 3, ∀ k < 9, 39/40 ≤ x + y j + z k) :
    351/40 ≤ 9*x + 3*(∑ j ∈ range 3, y j) + ∑ k ∈ range 9, z k := by
  have a : (∑ _j ∈ range 3, ∑ _k ∈ range 9, (39/40:ℝ)) ≤
      ∑ j ∈ range 3, ∑ k ∈ range 9, (x + y j + z k) :=
    sum_le_sum fun j hj => sum_le_sum fun k hk => h j (mem_range.mp hj) k (mem_range.mp hk)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at a
  push_cast at a
  linarith

/-- Number of jumps among the transitions with left endpoint below K. -/
def jumps (K : ℕ) := (range K).filter fun n => ¬ quiet n

theorem jumps_mono {a b : ℕ} (h : a ≤ b) : (jumps a).card ≤ (jumps b).card :=
  card_le_card (filter_subset_filter _ (range_mono h))

private theorem flat {a b : ℕ} (h : (jumps b).card ≤ (jumps a).card)
    (n : ℕ) (ha : a ≤ n) (hb : n < b) : quiet n := by
  by_contra hn
  have he : jumps a = jumps b := eq_of_subset_of_card_le
    (filter_subset_filter _ (range_mono (ha.trans hb.le))) h
  have hm : n ∈ jumps b := mem_filter.mpr ⟨mem_range.mpr hb,hn⟩
  rw [← he] at hm
  exact ha.not_gt (mem_range.mp (mem_filter.mp hm).1)

private def loss (i : ℕ) : ℕ := (jumps (6*i)).card + (jumps (18*i)).card

private theorem three_mono (i : ℕ) : threeSum i ≤ threeSum (i+1) := by
  have h (a b : ℕ) (hab : a ≤ b) : oddSum a ≤ oddSum b :=
    sum_le_sum_of_subset_of_nonneg (range_mono hab) fun _ _ _ => rate_nonneg _
  unfold threeSum
  linarith [h i (i+1) (by omega), h (3*i) (3*(i+1)) (by omega), h (9*i) (9*(i+1)) (by omega)]

private theorem block_step (i : ℕ) :
    351/40 + (threeSum i + 9*(loss i : ℝ)) ≤ threeSum (i+1) + 9*(loss (i+1) : ℝ) := by
  rcases lt_or_ge (loss i) (loss (i+1)) with hl|hl
  · have ha : (loss i : ℝ)+1 ≤ loss (i+1) := by exact_mod_cast hl
    linarith [three_mono i]
  have e := jumps_mono (show 6*i ≤ 6*(i+1) by omega)
  have f := jumps_mono (show 18*i ≤ 18*(i+1) by omega)
  unfold loss at hl
  have h3 : ∀ n, 6*i ≤ n → n ≤ 6*i+5 → quiet n :=
    fun n ha hb => flat (a := 6*i) (b := 6*(i+1)) (by omega) n ha (by omega)
  have h9 : ∀ n, 18*i ≤ n → n ≤ 18*i+17 → quiet n :=
    fun n ha hb => flat (a := 18*i) (b := 18*(i+1)) (by omega) n ha (by omega)
  have eq : loss (i+1) = loss i := by unfold loss; omega
  rw [eq]
  have a := block_average (rate (2*i+1)) (fun j => rate (2*(3*i+j)+1))
    (fun k => rate (2*(9*i+k)+1)) (fun _ hj _ hk => odd_block h3 h9 hj hk)
  simp only [threeSum, oddSum, mul_add 3 i 1, mul_add 9 i 1, mul_one]
  rw [sum_range_succ _ i, sum_range_add _ (3*i) 3, sum_range_add _ (9*i) 9]
  linarith

private theorem block_bound (k : ℕ) :
    351/40 * k ≤ threeSum k + 9*(loss k : ℝ) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, threeSum, oddSum, range_zero, sum_empty]
    positivity
  | succ i ih =>
    rw [Nat.cast_succ]
    linarith [block_step i]

private theorem growth (L j : ℕ) (hj : j ≤ 10) :
    891/40 * ((2:ℝ)^j - 1) * L ≤
      threeTotal (2^j*L) + 18*j*(jumps (9216*L)).card := by
  induction j with
  | zero =>
    norm_num
    unfold threeTotal cumulative
    linarith [rate_nonneg L.factorial, rate_nonneg (3*L).factorial, rate_nonneg (9*L).factorial]
  | succ j ih =>
    have hj' : j ≤ 9 := by omega
    have hu : 18 * (2^j*L) ≤ 9216*L := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right L (Nat.mul_le_mul_left 18
        (Nat.pow_le_pow_right (by decide : 0 < 2) hj'))
    have hl : (loss (2^j*L) : ℝ) ≤ 2*(jumps (9216*L)).card := by
      exact_mod_cast (show loss (2^j*L) ≤ 2*(jumps (9216*L)).card by
        unfold loss
        have := jumps_mono (show 6*(2^j*L) ≤ 9216*L by omega)
        have := jumps_mono hu
        omega)
    have a := block_bound (2^j*L)
    rw [scale_difference] at a
    push_cast at a
    rw [pow_succ' (2:ℕ), mul_assoc 2, pow_succ (2:ℝ), Nat.cast_succ]
    linarith [ih (by omega)]

/-- A positive proportion of the consecutive transitions have large jumps. -/
theorem many_jumps (L : ℕ) (hL : 0 < L) : L < (jumps (9216*L)).card := by
  have a := growth L 10 le_rfl
  have b := three_bound (2^10 * L)
  push_cast at b
  norm_num at a b
  have e : (L:ℝ) < (jumps (9216*L)).card := by
    linarith [show (0 : ℝ) < L by exact_mod_cast hL]
  exact_mod_cast e

theorem jump (L : ℕ) (hL : 0 < L) :
    ∃ n, L ≤ n ∧ n ≤ 9216*L ∧ ¬ quiet n := by
  by_contra! h
  apply (many_jumps L hL).not_ge
  apply le_trans _ (card_range L).le
  apply card_le_card
  intro n hn
  obtain ⟨hn,hq⟩ := mem_filter.mp hn
  exact mem_range.mpr (lt_of_not_ge (fun hle => hq (h n hle (mem_range.mp hn).le)))

end Curvy.JetContent
end
