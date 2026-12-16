module

public import Curvy.CompactPrimeTests
public import Curvy.PacketPrimeTrace
public import Curvy.LocalDilation

/-! # Both orientations of the centered prime distribution -/

@[expose] public section

namespace Curvy.SpectralTests

open ArithmeticFunction PacketPrimeTrace
noncomputable section

def signedTerm (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  -(vonMangoldt n / Real.sqrt n) * (g (Real.log n) + g (-Real.log n))

def symmetrize (g : ℝ → ℝ) (t : ℝ) := (g t + g (-t)) / 2

theorem signed_eq (g : ℝ → ℝ) :
    signedTerm g = primeTestTerm (symmetrize g) := by
  funext n
  unfold signedTerm primeTestTerm centeredPrimeWeight symmetrize
  ring

theorem even_eq {g : ℝ → ℝ} (hg : Function.Even g) :
    signedTerm g = primeTestTerm g := by
  rw [signed_eq, show symmetrize g = g by funext t; unfold symmetrize; rw [hg]; ring]

def packetTerm (g : ℝ → ℝ) (r : Nat.Primes × ℕ) : ℝ :=
  let L := Real.log (r.1.val : ℝ)
  let t := ((r.2+1 : ℕ) : ℝ) * L
  (-(L / Real.sqrt ((r.1.val : ℝ) ^ (r.2+1)))) * (g t + g (-t))

theorem packetTerm_eq (g : ℝ → ℝ) (r : Nat.Primes × ℕ) :
    packetTerm g r = signedTerm g (primePower r) := by
  unfold signedTerm primePower
  rw [vonMangoldt_apply_pow (Nat.succ_ne_zero _), vonMangoldt_apply_prime r.1.property,
    Nat.cast_pow, Real.log_pow]
  rfl

theorem reindex (g : ℝ → ℝ) (x : ℝ) :
    HasSum (packetTerm g) x ↔ HasSum (signedTerm g) x := by
  rw [show packetTerm g = signedTerm g ∘ primePower from funext (packetTerm_eq g)]
  apply primePower_injective.hasSum_iff
  intro n hn
  have hΛ := not_ne_iff.mp (mt vonMangoldt_ne_zero_iff.mp (mt primePower_range.mpr hn))
  simp [signedTerm, hΛ]

theorem finite_cutoff {g : ℝ → ℝ} {R : ℝ} {N : ℕ}
    (hs : Function.support g ⊆ Set.Icc (-R) R) (hn : ⌊Real.exp R⌋₊ ≤ N) :
    HasSum (packetTerm g) (primeTestSum (symmetrize g) N) := by
  rw [reindex, signed_eq]
  apply hasSum_primeTestSum _ hn
  intro t ht
  by_contra h
  have hlt : R < t := lt_of_not_ge h
  have h₁ := Function.support_subset_iff'.mp hs t (fun h => hlt.not_ge h.2)
  have h₂ := Function.support_subset_iff'.mp hs (-t) (fun h => (neg_lt_neg hlt).not_ge h.1)
  exact ht (by simp [symmetrize, h₁, h₂])

/-- For an arbitrary inverse coefficient, centering agrees in the two
directions exactly when the inverse mass is the primitive length over n. -/
theorem inverse_iff {n : ℝ} (hn : 0 < n) (L b : ℝ) :
    b * Real.exp (Real.log n / 2) = L * Real.exp (-Real.log n / 2) ↔ b = L / n := by
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, ← eq_div_iff (Real.exp_pos _).ne',
    div_div, ← Real.exp_add, add_halves, Real.exp_log hn]

theorem centered_pair {n : ℝ} (hn : 0 < n) (L : ℝ) :
    L * Real.exp (-Real.log n / 2) = L / Real.sqrt n ∧
    (L/n) * Real.exp (Real.log n / 2) = L / Real.sqrt n := by
  rw [← (inverse_iff hn L (L/n)).mpr rfl]
  have he : Real.exp (Real.log n / 2) = Real.sqrt n := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq hn.le (Real.exp_pos _).le).mpr
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log hn]
  rw [he]
  have hs := Real.sq_sqrt hn.le
  have hp := Real.sqrt_pos.mpr hn
  constructor <;> field_simp <;> rw [hs]

theorem local_centered_pair {p : ℕ} [hp : Fact p.Prime] (m : ℕ) (hm : 0 < m) :
    let u := (p : ℚ_[p]) ^ m
    let n := (p : ℝ) ^ m
    let L := Real.log (p : ℝ)
    L * (‖1 - u‖)⁻¹ * Real.exp (-Real.log n / 2) = L / Real.sqrt n ∧
    L * (‖1 - u⁻¹‖)⁻¹ * Real.exp (Real.log n / 2) = L / Real.sqrt n := by
  dsimp only
  have h := LocalDilation.prime_power_returns (p := p) m hm
  rw [h.1.1, h.2.1, mul_one, ← div_eq_mul_inv]
  have hp0 := hp.out.pos
  exact centered_pair (by positivity) _

variable {g : ℝ → ℝ}

theorem below_two (he : Function.Even g)
    (h : Set.Ioi 0 ∩ Function.support g ⊆ Set.Iio (Real.log 2)) :
    HasSum (packetTerm g) 0 :=
  (reindex g _).mpr (by rw [even_eq he]; exact hasSum_primeTest_below_two h)

theorem at_two (he : Function.Even g)
    (h : Set.Ioi 0 ∩ Function.support g ⊆ Set.Ioo 0 (Real.log 3)) :
    HasSum (packetTerm g) (-Real.sqrt 2 * Real.log 2 * g (Real.log 2)) :=
  (reindex g _).mpr (by rw [even_eq he]; exact hasSum_primeTest_two h)

theorem at_four (he : Function.Even g)
    (h : Set.Ioi 0 ∩ Function.support g ⊆ Set.Ioo (Real.log 3) (Real.log 5)) :
    HasSum (packetTerm g) (-Real.log 2 * g (Real.log 4)) :=
  (reindex g _).mpr (by rw [even_eq he]; exact hasSum_primeTest_four h)

theorem at_six (he : Function.Even g)
    (h : Set.Ioi 0 ∩ Function.support g ⊆ Set.Ioo (Real.log 5) (Real.log 7)) :
    HasSum (packetTerm g) 0 :=
  (reindex g _).mpr (by rw [even_eq he]; exact hasSum_primeTest_six h)

end
end Curvy.SpectralTests
