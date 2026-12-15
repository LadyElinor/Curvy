module

public import Curvy.PrimeWindow.CubeWindows
public import Curvy.PrimeWindow.Repetitions

/-! # A one-sided condition using only primes

Each successive factorial layer is replaced by its radical. The loss
has a nonzero quadratic main term, but it can be absorbed for every
positive exponent allowance. The starting threshold may increase.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Real Filter
noncomputable section

/-- A finite interval of integer samples, with no prime powers in the sum. -/
def primeBlock (ε : ℝ) (R : ℕ) : Prop :=
  ∀ n : ℕ, R ≤ n → n^2 ≤ R^3 → -primeCube n ≤ (n:ℝ)^2 * (n:ℝ)^ε

def PrimeWindows : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ R₀ : ℕ, 1 ≤ R₀ → ∃ R ≥ R₀, primeBlock ε R

theorem primeBlock_iff (ε : ℝ) (R : ℕ) :
    primeBlock ε R ↔ ∀ n : ℕ, R ≤ n → n^2 ≤ R^3 →
      (n:ℝ)^3 * (harmonic n:ℝ) - (n:ℝ)^2 * (n:ℝ)^ε ≤ log (radicalLayers (n^3) n) := by
  unfold primeBlock
  refine forall_congr' (fun n => imp_congr_right (fun _ => imp_congr_right (fun _ => ?_)))
  rw [radical_log]
  constructor <;> intro h <;> linarith

theorem keep_powers {ε : ℝ} {R : ℕ} (h : primeBlock ε R) : cubeBlock ε R :=
  fun n hl hu => (neg_le_neg (prime_le_cube n)).trans (h n hl hu)

theorem discard_powers {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, cubeBlock (ε/2) R → primeBlock ε R := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp correction_limit 1 zero_lt_one)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (cube_allowance he)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop B,eventually_ge_atTop K]
    with R hr hb hk
  intro h n hn ht
  have hp : 0 < (n:ℝ) := by exact_mod_cast hr.trans hn
  have hc : cube n - primeCube n ≤ 3 * (n:ℝ)^2 := by
    have he' := hB n (hb.trans hn)
    rw [Real.dist_eq,abs_lt] at he'
    exact (div_le_iff₀ (sq_pos_of_pos hp)).mp (by linarith)
  have ha := hK n (hk.trans hn)
  have hu : (n:ℝ)^(ε/2) + 3 ≤ (n:ℝ)^ε := by
    linarith [log_natCast_nonneg n,rpow_pos_of_pos hp (ε/2)]
  linarith only [hc,h n hn ht,mul_le_mul_of_nonneg_left hu (sq_nonneg (n:ℝ))]

/-- The unconditional estimate also survives deleting all repetitions. -/
theorem prime_sublinear {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, |primeCube n| ≤ δ * (n:ℝ)^3 := by
  filter_upwards [cube_sublinear (half_pos hδ),eventually_ge_atTop 1,
    Metric.tendsto_nhds.mp correction_limit 1 zero_lt_one,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (6/δ)] with n hb hn h ht
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc : cube n - primeCube n ≤ 3 * (n:ℝ)^2 := by
    rw [Real.dist_eq,abs_lt] at h
    exact (div_le_iff₀ (sq_pos_of_pos hp)).mp (by linarith)
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp ht) (sq_nonneg (n:ℝ))
  rw [abs_le] at hb ⊢
  constructor <;> linarith [prime_le_cube n,mul_pos hδ (pow_pos hp 3)]

theorem upper_iff_primes : Upper ↔ PrimeWindows := by
  rw [upper_iff_cubes]
  constructor
  · intro h ε he R₀ h₀
    obtain ⟨K,hK⟩ := eventually_atTop.mp (discard_powers he)
    obtain ⟨R,hR,hc⟩ := h (ε/2) (half_pos he) (max R₀ K) (le_max_of_le_left h₀)
    exact ⟨R,(le_max_left _ _).trans hR,hK R ((le_max_right _ _).trans hR) hc⟩
  · intro h ε he R₀ h₀
    obtain ⟨R,hR,hp⟩ := h ε he R₀ h₀
    exact ⟨R,hR,keep_powers hp⟩

theorem rh_of_primes (h : PrimeWindows) : RiemannHypothesis :=
  rh_of_upper (upper_iff_primes.mpr h)

/-- A single off-line zero forces violations at integer samples in
every sufficiently late block, even after deleting higher powers. -/
theorem prime_violations {s : ℂ} (hs : riemannZeta s = 0)
    {ε : ℝ} (he : 0 < ε) (hlt : 1/2 + ε < s.re) :
    ∀ᶠ R : ℕ in atTop, ∃ n : ℕ, R ≤ n ∧ n^2 ≤ R^3 ∧
      (n:ℝ)^2 * (n:ℝ)^ε < -primeCube n := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (violations hs (by linarith : 0 < 1/2+ε) hlt)
  filter_upwards [block_transfer he, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop T] with R hR h₁ h₂
  have h₃ : (1:ℝ) ≤ R := by exact_mod_cast h₁
  obtain ⟨y,hy,hv⟩ := hT ((R:ℝ)^2) (by nlinarith)
  have hz : ((R:ℝ)^2)^((3:ℝ)/2) = (R:ℝ)^3 := by
    rw [← rpow_natCast_mul (Nat.cast_nonneg R)]
    norm_num
  rw [hz] at hy
  by_contra! h
  exact hv.not_ge (hR (keep_powers h) _ hy)

end
end Curvy.PrimeWindow
