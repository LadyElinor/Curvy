module

public import Curvy.PrimeOrders.LogBounds

/-! # Conditional pair bounds and prime witnesses

Use the D estimates when the unpaired term is small and the X
estimate otherwise. Only the inequalities in Measurements are assumed.
-/

@[expose] public section
namespace Curvy.PrimeOrders
open ThreeSites Real
noncomputable section

variable {t : Triple}

theorem Xread.weaken {H S K : ℝ} {T : ℕ} (h : Xread H S T K) (ht : T ≠ 0) :
    0.10009*L T - H/12 < (S-σ T)/24 + K := by
  unfold Xread at h
  linarith [(σ_bounds ht).2]

def PairLog (H : ℝ) (u v : ℕ) := H < 65*log 2 + 12500*(σ u + σ v)/5027

theorem pair_logs (hs : t.a ≤ t.b) (h : Measurements t) :
    PairLog t.H t.b t.c ∧ PairLog t.H t.a t.c ∧ PairLog t.H t.a t.b := by
  have e := σ_triple t
  have hc : L t.c = t.H := rfl
  have lo := log_two_gt_d9
  unfold PairLog
  refine ⟨?_,?_,?_⟩
  · rcases le_total (ratio t) 0.455 with ha|ha
    · have hd := (h.near ha).sum
      linarith only [lo,hc,near_sizes ha,hd,(σ_bounds t.hb.ne').1,(σ_bounds t.hc.ne').1]
    · linarith only [lo,e,far_sizes ha,h.xa.weaken t.ha.ne',saving_nonneg t.a]
  · linarith only [lo,e,half_sizes hs,h.xb.weaken t.hb.ne',saving_nonneg t.b]
  · linarith only [lo,e,hc,h.xc.weaken t.hc.ne',saving_nonneg t.c]

theorem exponentiate {m n k : ℕ} {q : ℝ} (hm : 0 < m) (hn : n ≠ 0)
    (h : L m < k*log 2 + q*L (P n)) :
    (m:ℝ) < (2:ℝ)^k * (P n:ℝ)^q := by
  have hp := P_pos hn
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_rpow (by positivity)]
  exact h

def PairBound (m n : ℕ) := (m:ℝ) < 2^65 * (P n : ℝ)^((37500:ℝ)/5027)

theorem PairLog.bound {u v : ℕ} (h : PairLog t.H u v)
    (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v) : PairBound t.c (u*v) := by
  apply exponentiate (k := 65) t.hc (mul_ne_zero hu.ne' hv.ne')
  unfold PairLog at h
  rw [← σ_mul hu.ne' hv.ne' hc,σ,Triple.H] at h
  push_cast
  linarith

theorem pairs (hs : t.a ≤ t.b) (h : Measurements t) :
    PairBound t.c (t.b*t.c) ∧ PairBound t.c (t.a*t.c) ∧ PairBound t.c (t.a*t.b) := by
  obtain ⟨bc,ac,ab⟩ := pair_logs hs h
  exact ⟨bc.bound t.hb t.hc t.cop_bc, ac.bound t.ha t.hc t.cop_ac,
    ab.bound t.ha t.hb t.cop⟩

def Witness (n : ℕ) := ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧
  ReturnClasses.Support.depth p 4 n = 3 ∧ n.factorization p = 3

/-- For large sums at least two different sites have an exact order-three prime. -/
theorem two_sites (hs : t.a ≤ t.b) (h : Measurements t) (large : 2^65 ≤ t.c) :
    (Witness t.a ∧ Witness t.b) ∨ (Witness t.a ∧ Witness t.c) ∨
      (Witness t.b ∧ Witness t.c) := by
  obtain ⟨bc,ac,ab⟩ := pair_logs hs h
  have big : 65*log 2 ≤ t.H := by
    have h₁ := log_le_log (by norm_num : (0:ℝ)<2^65)
      (by exact_mod_cast large : (2:ℝ)^65 ≤ t.c)
    rw [log_pow] at h₁
    simpa [Triple.H,L] using h₁
  unfold PairLog at *
  by_cases ha : 0 < σ t.a
  · have wa := witness t.ha.ne' ha
    by_cases hb : 0 < σ t.b
    · exact Or.inl ⟨wa,witness t.hb.ne' hb⟩
    · exact Or.inr (Or.inl ⟨wa,witness t.hc.ne' (by linarith)⟩)
  · exact Or.inr (Or.inr ⟨witness t.hb.ne' (by linarith),witness t.hc.ne' (by linarith)⟩)

theorem sharp (hs : t.a ≤ t.b) (h : Measurements t)
    (clean : (Clean t.b ∧ Clean t.c) ∨ (Clean t.a ∧ Clean t.c) ∨
      (Clean t.a ∧ Clean t.b)) : t.c < 2^57 := by
  have hc : L t.c = t.H := rfl
  have e := σ_triple t
  have hl : t.H < 57*log 2 := by
    rcases clean with ⟨hb,hc'⟩|⟨ha,hc'⟩|⟨ha,hb⟩
    · have hd := h.sharpD hb hc'
      unfold Dread at hd
      linarith only [hd,hc,half_sizes hs,clean_zero t.hb.ne' hb,clean_zero t.hc.ne' hc',
        log_two_gt_d9]
    · linarith only [(h.sharpB ha hc').weaken t.hb.ne',e,half_sizes hs,clean_zero t.ha.ne' ha,
        clean_zero t.hc.ne' hc',log_two_gt_d9]
    · linarith only [(h.sharpC ha hb).weaken t.hc.ne',e,hc,clean_zero t.ha.ne' ha,
        clean_zero t.hb.ne' hb,log_two_gt_d9]
  have hr : (t.c:ℝ) < 2^57 := by
    have hp := t.hc
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    simpa [Triple.H,L] using hl
  exact_mod_cast hr

end
end Curvy.PrimeOrders
