module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.ZetaZeros

/-! # Prime circles and the Riemann zeta function

The unit-speed circle of period `L` has positive angular frequencies
`2πk / L` for positive integers `k`. We use this formula as the model.
All frequency sets below consist of real numbers, so repeated values count once.
-/

@[expose] public section

namespace Curvy

noncomputable section

/-- Period assigned to the prime `p` in logarithmic time. -/
def period (p : Nat.Primes) : ℝ := Real.log (p.val : ℝ)

theorem period_pos (p : Nat.Primes) : 0 < period p := p.property.log_pos

/-- With one reciprocal factor per prime, the actual infinite product converges to ζ. -/
theorem orbit_euler_product {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 - Complex.exp (-s * (period p : ℂ)))⁻¹)
      (riemannZeta s) := by
  have factor (p : Nat.Primes) :
      Complex.exp (-s * (period p : ℂ)) = (p.val : ℂ) ^ (-s) := by
    have hp : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
    rw [period, Complex.natCast_log, Complex.cpow_def_of_ne_zero hp, mul_comm]
  simpa only [factor] using riemannZeta_eulerProduct_hasProd hs

/-- First positive angular frequency on the circle for `p`. -/
def firstFrequency (p : Nat.Primes) : ℝ := 2 * Real.pi / period p

/-- Distinct first frequencies strictly between zero and `T`. -/
def firstFrequenciesBelow (T : ℝ) : Set ℝ :=
  Set.Ioo 0 T ∩ Set.range firstFrequency

theorem exists_firstFrequency_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Nat.Primes, 0 < firstFrequency p ∧ firstFrequency p < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (2 * Real.pi / ε))
  obtain ⟨q, hnq, hq⟩ := Nat.exists_infinite_primes n
  let p : Nat.Primes := ⟨q, hq⟩
  have hnq' : (n : ℝ) ≤ (q : ℝ) := by exact_mod_cast hnq
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hlog : 2 * Real.pi / ε < period p :=
    (Real.lt_log_iff_exp_lt hq').2 (hn.trans_le hnq')
  refine ⟨p, div_pos (mul_pos (by norm_num) Real.pi_pos) (period_pos p), ?_⟩
  apply (div_lt_iff₀ (period_pos p)).2
  simpa only [mul_comm] using (div_lt_iff₀ hε).1 hlog

/-- Even the first harmonics of independent prime circles accumulate at zero. -/
theorem firstFrequenciesBelow_infinite {T : ℝ} (hT : 0 < T) :
    (firstFrequenciesBelow T).Infinite := by
  classical
  intro hfin
  obtain ⟨p, hp, hpT⟩ := exists_firstFrequency_lt hT
  have hmem : firstFrequency p ∈ firstFrequenciesBelow T := ⟨⟨hp, hpT⟩, p, rfl⟩
  have hne : hfin.toFinset.Nonempty := ⟨_, hfin.mem_toFinset.mpr hmem⟩
  let m := hfin.toFinset.min' hne
  have hm : m ∈ firstFrequenciesBelow T := hfin.mem_toFinset.mp (Finset.min'_mem _ hne)
  obtain ⟨q, hq, hqm⟩ := exists_firstFrequency_lt hm.1.1
  have hqmem : firstFrequency q ∈ firstFrequenciesBelow T :=
    ⟨⟨hq, hqm.trans hm.1.2⟩, q, rfl⟩
  exact (not_le_of_gt hqm) (Finset.min'_le _ _ (hfin.mem_toFinset.mpr hqmem))

/-- Positive heights up to and including `T` of actual ζ zeros in the open critical strip.
This set forgets multiplicity and makes no assumption on the real part within the strip. -/
def zetaHeightsUpTo (T : ℝ) : Set ℝ :=
  {t | ∃ z : ℂ, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ T ∧ z.im = t}

theorem zetaHeightsUpTo_finite (T : ℝ) : (zetaHeightsUpTo T).Finite := by
  have hK : IsCompact (Complex.reProdIm (Set.Icc (0 : ℝ) 1) (Set.Icc 0 T)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  refine (hK.inter_riemannZetaZeros_finite.image Complex.im).subset ?_
  rintro t ⟨z, hz, hlo, hhi, hpos, hT, rfl⟩
  exact ⟨z, ⟨Complex.mem_reProdIm.mpr ⟨⟨hlo.le, hhi.le⟩, ⟨hpos.le, hT⟩⟩,
    mem_riemannZetaZeros.mpr hz⟩, rfl⟩

/-- Below every positive cutoff, infinitely many distinct first harmonics fail to
be heights of zeros in the critical strip. -/
theorem independent_circles_mismatch {T : ℝ} (hT : 0 < T) :
    (firstFrequenciesBelow T \ zetaHeightsUpTo T).Infinite :=
  (firstFrequenciesBelow_infinite hT).sdiff (zetaHeightsUpTo_finite T)

/-- Count positive harmonics up to `T` on a fixed finite collection of prime circles,
counting a mode separately on each circle. -/
def finiteModeCount (P : Finset Nat.Primes) (T : ℝ) : ℕ :=
  ∑ p ∈ P, ⌊T / (2 * Real.pi) * period p⌋₊

theorem harmonic_le_iff (p : Nat.Primes) (k : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (k : ℝ) * firstFrequency p ≤ T ↔ k ≤ ⌊T / (2 * Real.pi) * period p⌋₊ := by
  have hπ : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  rw [Nat.le_floor_iff (mul_nonneg (div_nonneg hT hπ.le) (period_pos p).le)]
  rw [firstFrequency, ← mul_div_assoc, div_le_iff₀ (period_pos p),
    div_mul_eq_mul_div₀, le_div_iff₀ hπ]

theorem finiteModeCount_le (P : Finset Nat.Primes) {T : ℝ} (hT : 0 ≤ T) :
    (finiteModeCount P T : ℝ) ≤ T / (2 * Real.pi) * ∑ p ∈ P, period p := by
  unfold finiteModeCount
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  exact Nat.floor_le (mul_nonneg (div_nonneg hT (by positivity)) (period_pos p).le)

/-- The smooth term in the Riemann–von Mangoldt formula for positive zero heights. -/
def smoothCount (T : ℝ) : ℝ :=
  T / (2 * Real.pi) * (Real.log (T / (2 * Real.pi)) - 1) + 7 / 8

/-- Every fixed finite collection grows more slowly than the smooth benchmark,
even after multiplying its mode count by any fixed nonnegative constant. -/
theorem finite_circles_below_smooth (P : Finset Nat.Primes) (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ T in Filter.atTop, c * (finiteModeCount P T : ℝ) < smoothCount T := by
  let L := ∑ p ∈ P, period p
  have hπ : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  filter_upwards [Filter.eventually_gt_atTop (Real.exp (c * L + 1) * (2 * Real.pi))] with T hT
  let u := T / (2 * Real.pi)
  have hu : Real.exp (c * L + 1) < u := (lt_div_iff₀ hπ).2 hT
  have hu0 : 0 < u := (Real.exp_pos _).trans hu
  have hlog : c * L + 1 < Real.log u := (Real.lt_log_iff_exp_lt hu0).2 hu
  have hT0 : 0 < T := (mul_pos (Real.exp_pos _) hπ).trans hT
  calc
    c * (finiteModeCount P T : ℝ) ≤ c * (u * L) :=
      mul_le_mul_of_nonneg_left (finiteModeCount_le P hT0.le) hc
    _ = u * (c * L) := by ring
    _ < u * (Real.log u - 1) := mul_lt_mul_of_pos_left (by linarith) hu0
    _ ≤ smoothCount T := by
      change _ ≤ u * (Real.log u - 1) + 7 / 8
      linarith

end

end Curvy
