module

public import Curvy.ArithmeticWindows
public import Mathlib.Topology.Algebra.Support

/-! # Finite prime-side sums for compactly supported tests

For an even test on logarithmic time, `centeredPrimeWeight` already includes
both time directions. Only positive sample times are needed. The finite-sum
identities below allow any function with the indicated support. They concern
the prime side and do not assume an identity with a spectral trace.
-/

@[expose] public section

namespace Curvy

/-- Contribution indexed by an integer; the von Mangoldt weight selects the prime powers. -/
noncomputable def primeTestTerm (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  centeredPrimeWeight n * g (Real.log n)

/-- Sum over the integers from 2 through the inclusive cutoff. -/
noncomputable def primeTestSum (g : ℝ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, primeTestTerm g n

private theorem primeTestTerm_of_lt_two (g : ℝ → ℝ) {n : ℕ} (hn : n < 2) :
    primeTestTerm g n = 0 := by
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl <;> simp [primeTestTerm, centeredPrimeWeight]

/-- Support bounded above by B needs only integers up to floor(exp B). -/
theorem hasSum_primeTestSum {g : ℝ → ℝ} {B : ℝ} {N : ℕ}
    (hB : Function.support g ⊆ Set.Iic B) (hN : ⌊Real.exp B⌋₊ ≤ N) :
    HasSum (primeTestTerm g) (primeTestSum g N) := by
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  by_cases hsmall : n < 2
  · exact primeTestTerm_of_lt_two g hsmall
  have hlarge : N < n := by
    by_contra! hle
    exact hn (Finset.mem_Icc.mpr ⟨Nat.le_of_not_gt hsmall, hle⟩)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have htime : B < Real.log n := (Real.lt_log_iff_exp_lt hnpos).mpr
    ((Nat.floor_lt (Real.exp_pos B).le).mp (hN.trans_lt hlarge))
  have hg : g (Real.log n) = 0 := Function.support_subset_iff'.mp hB _ (not_le.mpr htime)
  simp [primeTestTerm, hg]

/-- Every compactly supported test has a finite sum independent of sufficiently large cutoffs. -/
theorem compact_primeTestSum_stabilizes {g : ℝ → ℝ} (hg : HasCompactSupport g) :
    ∃ N : ℕ, ∀ M ≥ N, HasSum (primeTestTerm g) (primeTestSum g M) ∧
      primeTestSum g M = primeTestSum g N := by
  obtain ⟨B, hB⟩ := hg.isCompact.bddAbove
  have hs : Function.support g ⊆ Set.Iic B := fun _ hx ↦ hB (subset_tsupport g hx)
  refine ⟨⌊Real.exp B⌋₊, fun M hM ↦ ?_⟩
  have hm := hasSum_primeTestSum hs hM
  exact ⟨hm, hm.unique (hasSum_primeTestSum hs le_rfl)⟩

/-- If the positive support is confined between the logs of a and b, only integers
strictly between a and b can contribute. The endpoints are excluded. -/
theorem hasSum_primeTest_window {g : ℝ → ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : Set.Ioi 0 ∩ Function.support g ⊆ Set.Ioo (Real.log a) (Real.log b)) :
    HasSum (primeTestTerm g) (∑ n ∈ Finset.Ioo a b, primeTestTerm g n) := by
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  by_cases hsmall : n < 2
  · exact primeTestTerm_of_lt_two g hsmall
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hg : g (Real.log n) = 0 := by
    by_contra hne
    have ht := h ⟨Real.log_pos hn1, hne⟩
    have han := (Real.log_lt_log_iff (by exact_mod_cast ha) hnpos).mp ht.1
    have hnb := (Real.log_lt_log_iff hnpos (by exact_mod_cast hb)).mp ht.2
    exact hn (Finset.mem_Ioo.mpr ⟨by exact_mod_cast han, by exact_mod_cast hnb⟩)
  simp [primeTestTerm, hg]

theorem hasSum_primeTest_below_two {g : ℝ → ℝ}
    (h : Set.Ioi 0 ∩ Function.support g ⊆ Set.Iio (Real.log 2)) :
    HasSum (primeTestTerm g) 0 := by
  have h' : Set.Ioi 0 ∩ Function.support g ⊆ Set.Ioo (Real.log (1 : ℕ)) (Real.log (2 : ℕ)) := by
    intro t ht
    exact ⟨by simpa using ht.1, h ht⟩
  simpa only [show Finset.Ioo 1 2 = ∅ by decide, Finset.sum_empty]
    using hasSum_primeTest_window (by decide) (by decide) h'

theorem hasSum_primeTest_two {g : ℝ → ℝ}
    (h : Set.Ioi 0 ∩ Function.support g ⊆ Set.Ioo 0 (Real.log 3)) :
    HasSum (primeTestTerm g) (-Real.sqrt 2 * Real.log 2 * g (Real.log 2)) := by
  have h' : Set.Ioi 0 ∩ Function.support g ⊆ Set.Ioo (Real.log (1 : ℕ)) (Real.log (3 : ℕ)) := by
    simpa using h
  simpa only [show Finset.Ioo 1 3 = {2} by decide, Finset.sum_singleton, primeTestTerm,
    centeredPrimeWeight_two, Nat.cast_ofNat] using hasSum_primeTest_window (by decide) (by decide) h'

theorem hasSum_primeTest_four {g : ℝ → ℝ}
    (h : Set.Ioi 0 ∩ Function.support g ⊆ Set.Ioo (Real.log 3) (Real.log 5)) :
    HasSum (primeTestTerm g) (-Real.log 2 * g (Real.log 4)) := by
  have h' := hasSum_primeTest_window (a := 3) (b := 5) (by decide) (by decide) h
  simpa only [show Finset.Ioo 3 5 = {4} by decide, Finset.sum_singleton, primeTestTerm,
    centeredPrimeWeight_four, Nat.cast_ofNat] using h'

theorem hasSum_primeTest_six {g : ℝ → ℝ}
    (h : Set.Ioi 0 ∩ Function.support g ⊆ Set.Ioo (Real.log 5) (Real.log 7)) :
    HasSum (primeTestTerm g) 0 := by
  have h' := hasSum_primeTest_window (a := 5) (b := 7) (by decide) (by decide) h
  simpa only [show Finset.Ioo 5 7 = {6} by decide, Finset.sum_singleton, primeTestTerm,
    centeredPrimeWeight_six, zero_mul] using h'

end Curvy
