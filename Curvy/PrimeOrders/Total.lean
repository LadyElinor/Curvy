module

public import Curvy.PrimeOrders.Pairs
public import Curvy.PrimeOrders.Rates

/-! # Combining the readings on all three sites

The small-site argument uses both covers. The balanced case uses three
X readings, parity and the gap between zero and the first possible charge.
The two estimates for D and the three for X remain explicit inputs.
-/

@[expose] public section
namespace Curvy.PrimeOrders
open Real ThreeSites
noncomputable section
variable {t : Triple}

def TotalLog (t : Triple) (credit : ℝ) :=
  t.H + credit/4 < 42*log 2 + 5850000*σ t.N / 4362877

variable {credit : ℝ}

private theorem small (h : OtherReadings t) (he₀ : 0 ≤ credit)
    (hc : Xread t.H (σ t.N) t.c (0.6785 - saving t.c - credit))
    (ha : ratio t ≤ 1/6) : TotalLog t credit := by
  have hd := (h.small ha).sum
  have hb := h.xb
  unfold Xread at hb hc
  have eq : L t.c = t.H := rfl
  have he := savings t
  unfold TotalLog
  by_cases ev : 2 ∣ t.a
  · simp only [ev, ↓reduceIte] at hd
    rw [show saving t.a = 0.0945 by simp [saving,ev]] at he
    linarith only [he₀,hd,hb,hc,eq,he,small_sizes ha,log_two_gt_d9]
  · simp only [ev, ↓reduceIte] at hd
    rw [show saving t.a = 0 by simp [saving,ev]] at he
    linarith only [he₀,hd,hb,hc,eq,he,small_sizes ha,log_two_gt_d9]

private theorem balanced (hs : t.a ≤ t.b) (h : OtherReadings t) (he₀ : 0 ≤ credit)
    (xc : Xread t.H (σ t.N) t.c (0.6785 - saving t.c - credit))
    (ha : 1/6 ≤ ratio t) : TotalLog t credit := by
  have xa := h.xa
  have xb := h.xb
  unfold Xread at xa xb xc
  have eq : L t.c = t.H := rfl
  have sizes := large_sizes hs ha
  have es := savings t
  have e := σ_triple t
  unfold TotalLog
  by_contra! big
  have h₁ : σ t.N < 9.42 := by
    linarith only [he₀,big,log_two_gt_d9,e,es,eq,xa,xb,xc,sizes]
  have h₂ : (1/24-0.00720)*σ t.c + saving t.c < 0.0711 := by
    linarith only [he₀,h₁,big,log_two_gt_d9,xc,eq]
  have hz : σ t.c = 0 := by
    rcases σ_gap t.hc.ne' with hz|hz
    · exact hz
    · linarith only [h₂,hz,log_five_gt_d9,saving_nonneg t.c]
  have ho : saving t.c = 0 := by
    by_cases he : 2 ∣ t.c
    · rw [show saving t.c = 0.0945 by simp [saving,he]] at h₂
      linarith only [h₂,hz]
    · simp [saving,he]
  have h₃ : σ t.N < 4.823 := by
    linarith only [big,log_two_gt_d9,e,es,hz,ho,eq,xa,xb,xc,sizes]
  rcases σ_gap t.hN.ne' with hz'|hz'
  · linarith only [he₀,big,log_two_gt_d9,xc,hz',hz,ho,eq]
  · linarith only [h₃,hz',log_five_gt_d9]

/-- A quarter of any extra saving at the largest site survives both cases. -/
theorem total_credit (hs : t.a ≤ t.b) (h : OtherReadings t) (he : 0 ≤ credit)
    (xc : Xread t.H (σ t.N) t.c (0.6785 - saving t.c - credit)) : TotalLog t credit :=
  (le_total (ratio t) (1/6)).elim (small h he xc) (balanced hs h he xc)

theorem total_log (hs : t.a ≤ t.b) (h : Measurements t) : TotalLog t 0 :=
  total_credit hs h.toOtherReadings le_rfl (by simpa using h.xc)

/-- Strengthened input at c. The losses from the other two terms and the
small-prime corrections are still needed. -/
def Rated (t : Triple) :=
  bill t.c - t.H/12 < (σ t.a + σ t.b)/24 + (0.6785 - saving t.c)

/-- Curvy's refinement, conditional on retaining the incremental X rates. -/
theorem refined (hs : t.a ≤ t.b) (h : OtherReadings t) (hr : Rated t) :
    t.H + 0.002244375 * tail t.c <
      42 * log 2 + (17550000/4362877)*L (P t.N) := by
  unfold Rated at hr
  rw [bill_eq t.hc.ne'] at hr
  have xc : Xread t.H (σ t.N) t.c
      (0.6785 - saving t.c - 0.0089775*tail t.c) := by
    unfold Xread
    linarith only [hr,σ_triple t]
  have ht := total_credit hs h (mul_nonneg (by norm_num) (tail_nonneg _)) xc
  unfold TotalLog at ht
  rw [σ] at ht
  linarith only [ht]

theorem gap_refined (hs : t.a ≤ t.b) (h : OtherReadings t) (hr : Rated t) :
    log t.step + t.first + 0.002244375 * tail t.c <
      42 * log 2 + (17550000/4362877)*L (P t.N) := by
  rw [t.log_step,sub_add_cancel]
  exact refined hs h hr

def TotalBound (t : Triple) :=
  (t.c:ℝ) < 2^42 * (P t.N : ℝ)^((17550000:ℝ)/4362877)

/-- On the dense subfamily the stronger elementary inequality suffices. -/
theorem total_dense (t : Triple) (h : t.N ≤ P t.N ^ 8) : TotalBound t := by
  have hp := P_pos t.hN.ne'
  have h₁ := log_le_log (Nat.cast_pos.mpr t.hc) (Nat.cast_le.mpr (dense t h) :
    (t.c:ℝ) ≤ ((P t.N ^ 4 : ℕ):ℝ))
  rw [Nat.cast_pow,log_pow] at h₁
  apply exponentiate (k := 42) t.hc t.hN.ne'
  unfold L
  push_cast at *
  linarith only [h₁,log_two_gt_d9,log_natCast_nonneg (P t.N)]

theorem total (hs : t.a ≤ t.b) (h : Measurements t) : TotalBound t := by
  apply exponentiate (k := 42) t.hc t.hN.ne'
  have ht := total_log hs h
  unfold TotalLog σ Triple.H at ht
  push_cast
  linarith

/-- For the total estimate, only the sparse inputs need further comparison. -/
theorem total_of_sparse (hs : t.a ≤ t.b) (h : P t.N ^ 8 < t.N → Measurements t) :
    TotalBound t := by
  rcases le_or_gt t.N (P t.N ^ 8) with h'|h'
  · exact total_dense t h'
  · exact total hs (h h')

end
end Curvy.PrimeOrders
