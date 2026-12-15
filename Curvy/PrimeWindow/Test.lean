module

public import Curvy.ReturnClasses.BlockExterior

/-!
# A prime-side test for the zeta component of the window criterion

The arithmetic normalization follows the zeta expression on page 3 of
Levent Alpöge's announcement, https://alpo.ge/remark.pdf.

The results concern the prime side. They require neither a zero list nor RH.
The test has corners, so this file does not apply a smooth explicit formula
to it. It proves neither the upper estimate nor the Landau implication.
-/

@[expose] public section
namespace Curvy.PrimeWindow

open ArithmeticFunction SpectralTests Real
noncomputable section

/-- The even test vanishes outside the interval [-log y, log y] for y ≥ 1. -/
def kernel (y t : ℝ) : ℝ := sinh (max (log y - |t|) 0 / 2)

/-- The uncentered sum. The omitted term at n = 1 has zero von Mangoldt weight. -/
def weighted (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 ⌊y⌋₊, vonMangoldt n * (y / n - 1)

/-- Zeta component of the original smoothed remainder. -/
def remainder (y : ℝ) := weighted y - y * log y + (1 + eulerMascheroniConstant) * y

theorem even (y : ℝ) : Function.Even (kernel y) := by
  intro t
  simp only [kernel, abs_neg]

theorem support (y : ℝ) :
    Function.support (kernel y) ⊆ Set.Icc (-log y) (log y) := by
  intro t h
  have ht : |t| < log y := by
    by_contra! he
    exact h (by simp [kernel, max_eq_right (sub_nonpos.mpr he)])
  exact abs_le.mp ht.le

/-- Each positive power of p contributes log p times the linear weight. -/
theorem entry {y : ℝ} {n : ℕ} (hn : 2 ≤ n) (hny : (n : ℝ) ≤ y) :
    -(√y) * primeTestTerm (kernel y) n = vonMangoldt n * (y / n - 1) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hy : 0 < y := hn0.trans_le hny
  have sn : 0 < √(n : ℝ) := sqrt_pos.mpr hn0
  have sy : 0 < √y := sqrt_pos.mpr hy
  rw [primeTestTerm, centeredPrimeWeight, kernel, abs_of_nonneg (log_nonneg hn1),
    max_eq_left (sub_nonneg.mpr (log_le_log hn0 hny)), sinh_eq, exp_neg, exp_half,
    exp_sub, exp_log hy, exp_log hn0, sqrt_div hy.le]
  field_simp
  ring_nf
  simp only [sq_sqrt hy.le, sq_sqrt hn0.le]
  ring

theorem finite_sum {y : ℝ} (hy : 0 < y) :
    -(√y) * primeTestSum (kernel y) ⌊y⌋₊ = weighted y := by
  rw [primeTestSum, weighted, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  exact entry hl ((Nat.cast_le.mpr hu).trans (Nat.floor_le hy.le))

theorem packet_sum {y : ℝ} (hy : 0 < y) :
    HasSum (packetTerm (kernel y)) (primeTestSum (kernel y) ⌊y⌋₊) := by
  rw [reindex, even_eq (even y)]
  exact hasSum_primeTestSum (fun _ ht => (support y ht).2) (by rw [exp_log hy])

theorem packet_identity {y : ℝ} (hy : 0 < y) :
    remainder y = -(√y) * (∑' r, packetTerm (kernel y) r) - y * log y +
      (1 + eulerMascheroniConstant) * y := by
  rw [(packet_sum hy).tsum_eq, finite_sum hy, remainder]

open ReturnClasses

/-- All choices of face marks and precision give the same prime contribution. -/
theorem marked_sum (q : Companions.Chain) (K : Marked.Caps) (x v z : ℕ)
    {y : ℝ} (hy : 0 < y) :
    HasSum (Marked.signed q K x v z (kernel y)) (primeTestSum (kernel y) ⌊y⌋₊ : ℂ) := by
  have he : Marked.signed q K x v z (kernel y) =
      fun r => (packetTerm (kernel y) r : ℂ) := by
    rw [Marked.signed_eq q K x v z 0]
    funext r
    rw [← Geometry.return_eq (fun _ => 0)]
    exact Descent.centered_returns 0 r.1 (kernel y) r.2
  rw [he]
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    (packet_sum hy).map Complex.ofRealCLM Complex.ofRealCLM.continuous

theorem marked_identity (q : Companions.Chain) (K : Marked.Caps) (x v z : ℕ)
    {y : ℝ} (hy : 0 < y) :
    remainder y = -(√y) * (∑' r, Marked.signed q K x v z (kernel y) r).re -
      y * log y + (1 + eulerMascheroniConstant) * y := by
  rw [(marked_sum q K x v z hy).tsum_eq, Complex.ofReal_re, finite_sum hy, remainder]

/-- The one-sided inequality reverses because Curvy counts returns with a minus sign. -/
theorem bound_iff (q : Companions.Chain) (K : Marked.Caps) (x v z : ℕ)
    {y : ℝ} (hy : 0 < y) (ε : ℝ) :
    remainder y ≤ y ^ ((1:ℝ)/2 + ε) ↔
      √y * (1 + eulerMascheroniConstant - log y) - y ^ ε ≤
        (∑' r, Marked.signed q K x v z (kernel y) r).re := by
  rw [marked_identity q K x v z hy, rpow_add hy, ← sqrt_eq_rpow,
    ← mul_le_mul_iff_right₀ (sqrt_pos.mpr hy) (b := √y *
      (1 + eulerMascheroniConstant - log y) - y ^ ε)]
  rw [mul_sub, ← mul_assoc, mul_self_sqrt hy.le]
  constructor <;> intro h <;> linarith only [h]

/-- The estimate must hold at every real scale of arbitrarily late whole windows.
The initial threshold, and hence the window, may depend on the exponent. -/
def onWindows (P : ℝ → ℝ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ Y₀ : ℝ, 1 ≤ Y₀ → ∃ Y ≥ Y₀,
    ∀ y ∈ Set.Icc Y (Y ^ ((3:ℝ)/2)), P ε y

theorem window_iff (q : Companions.Chain) (K : Marked.Caps) (x v z : ℕ) :
    onWindows (fun ε y => remainder y ≤ y ^ ((1:ℝ)/2 + ε)) ↔
    onWindows (fun ε y => √y * (1 + eulerMascheroniConstant - log y) - y ^ ε ≤
      (∑' r, Marked.signed q K x v z (kernel y) r).re) := by
  constructor
  · intro h ε he Y₀ h₀
    obtain ⟨Y,hY,hw⟩ := h ε he Y₀ h₀
    refine ⟨Y,hY,fun y hy => ?_⟩
    have hp := zero_lt_one.trans_le (h₀.trans (hY.trans hy.1))
    exact (bound_iff q K x v z hp ε).mp (hw y hy)
  · intro h ε he Y₀ h₀
    obtain ⟨Y,hY,hw⟩ := h ε he Y₀ h₀
    refine ⟨Y,hY,fun y hy => ?_⟩
    have hp := zero_lt_one.trans_le (h₀.trans (hY.trans hy.1))
    exact (bound_iff q K x v z hp ε).mpr (hw y hy)

end
end Curvy.PrimeWindow
