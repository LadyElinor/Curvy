module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Periods on the residual fiber and at the completion point

A rational return represented by n/m identifies two positive power images,
possibly after a further common multiplier k. At an admissible residual
point, all odd prime heights are finite and doubling fixes the Galois
class. At a point fixed by every power the rational return times are dense.
-/

@[expose] public section

namespace Curvy.ResidualPeriods

/-- The logarithmic return times in a localization by positive integers. -/
def periods {X : Type*} (D : ℕ → X → X) (x : X) : Set ℝ :=
  {t | ∃ n m k : ℕ, 0 < n ∧ 0 < m ∧ 0 < k ∧
    D (k * n) x = D (k * m) x ∧ t = Real.log ((n : ℝ) / m)}

/-- Equality of all odd-prime exponents leaves exactly the odd part unchanged. -/
theorem odd_parts_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → n.factorization p = m.factorization p) :
    ordCompl[2] n = ordCompl[2] m := by
  apply Nat.eq_of_factorization_eq (Nat.ordCompl_pos 2 hn.ne').ne'
    (Nat.ordCompl_pos 2 hm.ne').ne'
  intro p
  rw [Nat.factorization_ordCompl, Nat.factorization_ordCompl]
  by_cases htwo : p = 2
  · subst p
    simp
  rw [Finsupp.erase_ne htwo, Finsupp.erase_ne htwo]
  by_cases hp : p.Prime
  · exact h p hp htwo
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The ratio is the signed dyadic power specified by the two 2-adic valuations. -/
theorem ratio_eq_dyadic {n m : ℕ} (hm : 0 < m)
    (h : ordCompl[2] n = ordCompl[2] m) :
    (n : ℝ) / m = (2 : ℝ) ^ ((n.factorization 2 : ℤ) - m.factorization 2) := by
  rw [zpow_natCast_sub_natCast₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have en : (2 : ℝ) ^ n.factorization 2 * (ordCompl[2] n : ℕ) = n := by
    exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self n 2
  have em : (2 : ℝ) ^ m.factorization 2 * (ordCompl[2] m : ℕ) = m := by
    exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self m 2
  have hd : ((ordCompl[2] m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.ordCompl_pos 2 hm.ne').ne'
  rw [h] at en
  rw [← en, ← em, mul_div_mul_right _ _ hd]

/-- This includes possible returns identified only after localization. The
arithmetic inputs are a fixed dyadic return and the valuation laws at x. -/
theorem admissible_periods {X : Type*} (D : ℕ → X → X) (x : X)
    (one : D 1 x = x) (double : ∀ n, 0 < n → D (2 * n) x = D n x)
    (h : ℕ → X → ℕ)
    (shift : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ n, 0 < n →
      h p (D n x) = h p x + n.factorization p) :
    periods D x = Set.range (fun j : ℤ => (j : ℝ) * Real.log 2) := by
  have fix (j : ℕ) : D (2^j) x = x := by
    induction j with
    | zero => simpa using one
    | succ j ih => rw [pow_succ', double _ (by positivity), ih]
  ext t
  constructor
  · rintro ⟨n, m, k, hn, hm, hk, hret, rfl⟩
    have e := odd_parts_eq hn hm (fun p hp h2 => by
      have v := congrArg (h p) hret
      rw [shift p hp h2 _ (Nat.mul_pos hk hn), shift p hp h2 _ (Nat.mul_pos hk hm),
        Nat.factorization_mul hk.ne' hn.ne', Nat.factorization_mul hk.ne' hm.ne',
        Finsupp.add_apply, Finsupp.add_apply] at v
      omega)
    refine ⟨(n.factorization 2 : ℤ) - m.factorization 2, ?_⟩
    rw [ratio_eq_dyadic hm e, Real.log_zpow]
  · rintro ⟨j, rfl⟩
    cases j with
    | ofNat j =>
      refine ⟨2^j, 1, 1, by positivity, by decide, by decide, ?_, ?_⟩
      · simpa only [one_mul, mul_one, one] using fix j
      · simp [Real.log_pow]
    | negSucc j =>
      refine ⟨1, 2^(j+1), 1, by decide, by positivity, by decide, ?_, ?_⟩
      · simpa only [one_mul, mul_one, one] using (fix (j+1)).symm
      · simp [Real.log_pow]
        ring

/-- At a point fixed by all powers, every open interval contains a return. -/
theorem fixed_period_in_interval {X : Type*} (D : ℕ → X → X) (x : X)
    (fixed : ∀ n, 0 < n → D n x = x) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ periods D x, a < t ∧ t < b := by
  obtain ⟨r, ar, rb⟩ := exists_rat_btwn (Real.exp_lt_exp.mpr hab)
  have hpos : 0 < (r : ℝ) := (Real.exp_pos _).trans ar
  have hr : 0 < r := by exact_mod_cast hpos
  have hnum : 0 < r.num := Rat.num_pos.mpr hr
  have hden : 0 < r.den := Nat.pos_of_ne_zero r.den_ne_zero
  refine ⟨Real.log r, ⟨r.num.toNat, r.den, 1, by omega, hden, by decide, ?_, ?_⟩,
    (Real.lt_log_iff_exp_lt hpos).mpr ar, (Real.log_lt_iff_lt_exp hpos).mpr rb⟩
  · rw [fixed _ (by simp; omega), fixed _ (by simpa)]
  · have hh : (r.num : ℝ) = (r.num.toNat : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hnum.le).symm
    rw [Rat.cast_def, hh]

/-- For a dyadic set of periods, log 2 is the primitive positive return. -/
theorem least_dyadic_period :
    IsLeast (Set.Ioi (0 : ℝ) ∩ Set.range (fun j : ℤ => (j : ℝ) * Real.log 2)) (Real.log 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨⟨hlog, ⟨1, by simp⟩⟩, ?_⟩
  rintro _ ⟨ht, j, rfl⟩
  change 0 < (j : ℝ) * Real.log 2 at ht
  have hj : (0 : ℝ) < j := (mul_pos_iff_of_pos_right hlog).mp ht
  have hjz : (0 : ℤ) < j := by exact_mod_cast hj
  have hje : (1 : ℝ) ≤ j := by exact_mod_cast (show (1 : ℤ) ≤ j by omega)
  exact le_mul_of_one_le_left hlog.le hje

/-- Every positive period of the fully fixed point has a smaller positive period. -/
theorem no_least_fixed_period {X : Type*} (D : ℕ → X → X) (x : X)
    (fixed : ∀ n, 0 < n → D n x = x) (t : ℝ) :
    ¬ IsLeast (Set.Ioi (0 : ℝ) ∩ periods D x) t := by
  rintro ⟨⟨ht, _⟩, hleast⟩
  obtain ⟨u, hu, hpos, hlt⟩ := fixed_period_in_interval D x fixed ht
  exact hlt.not_ge (hleast ⟨hpos, hu⟩)

end Curvy.ResidualPeriods
