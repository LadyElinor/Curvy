module

public import Curvy.PrimeWindow.LayerComparison
public import Mathlib.NumberTheory.LSeries.WeakPNT

/-! # An unconditional bound uniform in the cap

For a fixed cap the prime number theorem controls every layer. Choose
one such cap to approximate the smoothed remainder, then use that
remainder to cover all large caps simultaneously. A direct termwise
bound at an unbounded cap would incur the growing harmonic factor.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Finset Real Filter Asymptotics
noncomputable section

variable {y δ : ℝ} {m N : ℕ}

/-- Only a relative estimate on the finite interval [y−1,my] is needed. -/
theorem finite_band (hy : 1 ≤ y) (hm : 0 < m) (hN : ⌊m*y⌋₊ = N)
    (h : ∀ t ∈ Set.Icc (y-1) (m*y), |Chebyshev.psi t - t| ≤ δ*t) :
    |layerError N m| ≤ δ * N * (harmonic m:ℝ) := by
  obtain ⟨hn,hl,hu⟩ := cell_bounds hy hm hN
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [layerError_eq,harmonic_sum,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  obtain ⟨hj,hjm⟩ := mem_Ioc.mp hj
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hp : (0:ℝ) < j := by linarith
  rw [← div_eq_mul_inv,mul_div_assoc]
  apply h
  constructor
  · rw [le_div_iff₀ hp]
    have had := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjm : (j:ℝ) ≤ m) (sub_nonneg.mpr hy)
    linarith
  · exact (div_le_self (Nat.cast_nonneg _) hj').trans hl

private theorem pnt_band (hδ : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, ∀ t ≥ y-1, |Chebyshev.psi t - t| ≤ δ*t := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp Chebyshev.tendsto_psi_div_atTop) δ hδ)
  filter_upwards [eventually_ge_atTop (T+1),eventually_ge_atTop (2:ℝ)] with y hy hy'
  intro t ht
  have hp : 0 < t := by linarith
  have h := hT t (by linarith)
  rw [Real.dist_eq,div_sub_one hp.ne',abs_div,abs_of_pos hp] at h
  exact (div_le_iff₀ hp).mp h.le

/-- For any *fixed upper limit* K this statement is simultaneous in
all caps between 1 and K. -/
theorem bounded_caps (K : ℕ) (hδ : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, ∀ m : ℕ, 0 < m → m ≤ K →
      |layerError ⌊m*y⌋₊ m| ≤ δ * ⌊m*y⌋₊ := by
  have hp : 0 < 2 + log K := by linarith [log_natCast_nonneg K]
  filter_upwards [pnt_band (div_pos hδ hp),eventually_ge_atTop (1:ℝ)] with y he hy
  intro m hm hmk
  have hh := finite_band hy hm rfl (fun t ht => he t ht.1)
  apply hh.trans
  have hu : (harmonic m:ℝ) ≤ 2 + log K :=
    (harmonic_bounds hm).2.trans (by gcongr)
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ δ / (2 + log K) * ⌊m*y⌋₊)).trans
  rw [mul_right_comm,div_mul_cancel₀ _ hp.ne']

theorem remainder_sublinear : remainder =o[atTop] (fun y : ℝ => y) := by
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨K,hK⟩ := exists_nat_gt (26 / c)
  have hK' : (0:ℝ) < K := lt_trans (by positivity) hK
  have hk : 0 < K := by exact_mod_cast hK'
  filter_upwards [bounded_caps K (half_pos hc),eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (log K)] with y he hy hlog
  have hv := he K hk le_rfl
  have hn := (cell_bounds hy hk rfl).2.1
  have h₁ := hv.trans (mul_le_mul_of_nonneg_left hn (half_pos hc).le)
  have h₂ := layer_comparison hy hk rfl
  have h₃ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc).mp hK).le
    (by linarith : 0 ≤ y)
  simp only [Real.norm_eq_abs,abs_of_pos (by linarith : 0 < y)]
  apply le_of_mul_le_mul_left _ hK'
  rw [← abs_of_pos hK',← abs_mul,abs_of_pos hK']
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

/-- No dependence of the starting threshold on m, even if m grows
faster than any prescribed function of y. -/
theorem uniform_caps (hδ : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, ∀ m : ℕ, 0 < m →
      |layerError ⌊m*y⌋₊ m| ≤ δ * (m*y) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (48 / δ)
  filter_upwards [bounded_caps K hδ,remainder_sublinear.bound (half_pos hδ),
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4/δ)] with y he hg hy hy'
  intro m hm
  have h0 : 0 < y := by linarith
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hn := (cell_bounds hy hm rfl).2.1
  rcases le_total m K with h|h
  · exact (he m hm h).trans (mul_le_mul_of_nonneg_left hn hδ.le)
  have h₁ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hδ).mp
    (hK.trans_le (Nat.cast_le.mpr h : (K:ℝ) ≤ m))).le h0.le
  have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hy') hp.le
  have h₃ := log_le_sub_one_of_pos hp
  have hb := layer_comparison hy hm rfl
  simp only [Real.norm_eq_abs,abs_of_pos h0] at hg
  have h₄ := mul_le_mul_of_nonneg_left hg hp.le
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp] at h₄
  rw [abs_le] at hb h₄ ⊢
  constructor <;> linarith

/-- Uniform o(N) on the entire region N/m tending to infinity. -/
theorem uniform_region (hδ : 0 < δ) :
    ∃ T : ℝ, ∀ N m : ℕ, 0 < m → T*m ≤ N → |layerError N m| ≤ δ*N := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (uniform_caps hδ)
  refine ⟨T,fun N m hm hn => ?_⟩
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have h := hT ((N:ℝ)/m) ((le_div_iff₀ hp).mpr hn) m hm
  rwa [mul_div_cancel₀ _ hp.ne',Nat.floor_natCast] at h

end
end Curvy.PrimeWindow
