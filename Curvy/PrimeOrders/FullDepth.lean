module

public import Curvy.PrimeOrders.FibreMean
import Mathlib.Tactic.FieldSimp

/-! # An isolated test with no loss of derivative depth

When p divides m, the first-order error laws allow d = c on measured
flags. The breakpoints coincide. This improves the level, but the
additional gain must not be propagated as a permanent marginal rate.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.Isolated
open Real

def fullWeight (S m : ℝ) := scale S * m / 2
def fullValue (S m : ℝ) := (scale S * m - m/2) / (3/2)

theorem full_optimum {m S : ℝ} (hm : 0 < m) (h : S = short ∨ S = long) :
    gain S m m (fullWeight S m) = fullValue S m ∧
    ∀ w : ℝ, gain S m m w ≤ fullValue S m := by
  obtain ⟨hl,hu⟩ := scale_range h
  have hs : 0 < scale S := exp_pos _
  have hx : 1 ≤ 2/scale S := (le_div_iff₀ hs).mpr (by linarith)
  have hy : 2/scale S ≤ 4 := (div_le_iff₀ hs).mpr (by linarith)
  have he : log (2/scale S) + log (2/scale S) - log 4 = S := by
    rw [log_div (by norm_num) hs.ne',scale,log_exp,
      show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    ring
  have e := support (c:=m) (d:=m) hx le_rfl hy he
  have hw : fullWeight S m * (2/scale S) = m := by
    unfold fullWeight
    field_simp
  have eq : (m/(2/scale S)+(2*m-m)/(2/scale S)-m/2)/(3/2) = fullValue S m := by
    unfold fullValue
    field_simp
    ring
  rw [← eq]
  exact ⟨(e _).2 (by unfold fullWeight;positivity) hw (by rw [hw];ring), fun w => (e w).1⟩

theorem full_mean (m : ℝ) :
    (fullValue short m + fullValue long m)/4 = m*slope := by
  unfold fullValue slope K
  ring

def adjusted (p m : ℕ) := if p ∣ m then (m:ℝ)*slope else mean m

theorem bonus {p m : ℕ} (hm : 3 ≤ m) (hd : p ∣ m) :
    adjusted p m - mean m = K*((m:ℝ)-radius m)/6 ∧ mean m < adjusted p m := by
  have e : adjusted p m - mean m = K*((m:ℝ)-radius m)/6 := by
    rw [adjusted,ite_eq_left hd,mean_eq,slope]
    ring
  have h := (gap (by exact_mod_cast hm : (3:ℝ) ≤ m)).1
  have hk : 0 < K := by linarith [K_range.1]
  exact ⟨e,sub_pos.mp (e.symm ▸ (show 0 < K*((m:ℝ)-radius m)/6 by positivity))⟩

theorem five_exception :
    0.152218164 < adjusted 5 5 - adjusted 5 4 ∧
    adjusted 5 5 - adjusted 5 4 < 0.152218166 ∧
    0.09253 < adjusted 5 6 - adjusted 5 5 ∧
    adjusted 5 6 - adjusted 5 5 < 0.09254 ∧
    adjusted 5 6 - adjusted 5 5 < slope := by
  have hl : 5.9160797 < radius 6 := by
    nlinarith [radius_sq (m:=6) (by norm_num),radius_pos (m:=6) (by norm_num)]
  have hu : radius 6 < 5.9160798 := by nlinarith [radius_sq (m:=6) (by norm_num)]
  have hk : 0 < K := by linarith [K_range.1]
  have hb : 0.6739309 < mean 6 ∧ mean 6 < 0.6739311 := by
    rw [mean_eq]
    constructor
    · linarith [mul_lt_mul_of_pos_left hl hk,K_range.1]
    · linarith [mul_lt_mul_of_pos_left hu hk,K_range.2]
  simp only [adjusted,show ¬5 ∣ 4 by decide,show ¬5 ∣ 6 by decide,dvd_refl,↓reduceIte,
    Nat.cast_ofNat]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith [four.1,four.2,slope_range.1,slope_range.2,hb.1,hb.2]

end Curvy.PrimeOrders.Isolated

namespace Curvy.PrimeOrders.LocalX
open Isolated
variable {p : ℕ} [Fact p.Prime] {i b : PadicAlgCl p} {m : ℕ}

def fullTest (u : PadicAlgCl p) :=
  if ‖u^3-1‖ < 1 then
    let c := order p ‖u^3-1‖
    gain short c c (fullWeight short c)
  else if ‖u^3+1‖ < 1 then
    let c := order p ‖u^3+1‖
    gain long c c (fullWeight long c)
  else gain 0 0 0 0

theorem full_away {u : PadicAlgCl p} (h : ‖u^3‖ ≠ 1) : fullTest u = 0 := by
  have a : ¬ ‖u^3-1‖ < 1 := fun hy => h (near_unit hy)
  have b : ¬ ‖u^3+1‖ < 1 := fun hy => h
    (perturb (x:=-1) (by simp) (by simpa using hy))
  rw [fullTest,ite_eq_right a,ite_eq_right b,off _ le_rfl,zero_div]

theorem full_average (hp : 5 ≤ p) (hi : i^2 = -1) (hm : 0 < m)
    (hb : ‖b-1‖ = distance p m) :
    (∑ u ∈ fibre i b, fullTest u) / 12 = (m:ℝ)*slope := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨hd,hl⟩ := dist_bounds hp hm
  have ht := (one_lt_inv₀ hd).mpr hl
  rw [quarters hp hi hm hb fullTest 0 0 (fullValue long m) (fullValue short m)
    (fun _ h => full_away (h.trans_ne ht.ne'))
    (fun _ h => full_away (h.trans_ne hl.ne)) ?_ ?_,← full_mean]
  · ring
  · intro u h
    rw [fullTest,ite_eq_right (not_lt.mpr (excludes_other hp (h.trans_lt hl)).ge),
      ite_eq_left (h.trans_lt hl)]
    dsimp only
    rw [h,read_order hp,(full_optimum hm' (Or.inr rfl)).1]
  · intro u h
    rw [fullTest,ite_eq_left (h.trans_lt hl)]
    dsimp only
    rw [h,read_order hp,(full_optimum hm' (Or.inl rfl)).1]

theorem adjusted_average (hp : 5 ≤ p) (hi : i^2 = -1) (hm : 3 ≤ m)
    (hb : ‖b-1‖ = distance p m) :
    (∑ u ∈ fibre i b, if p ∣ m then fullTest u else test u) / 12 = adjusted p m := by
  by_cases h : p ∣ m
  · simpa [adjusted,h] using full_average hp hi (by omega) hb
  · simpa [adjusted,h] using average hp hi hm hb

end Curvy.PrimeOrders.LocalX
end
