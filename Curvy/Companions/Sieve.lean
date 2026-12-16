module

public import Curvy.Companions.ThreeSites
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Nat.Cast.Order.Field

/-! Short intervals containing an integer coprime to a given modulus.
The deliberately elementary bound is exponential only in the number of distinct primes. -/
@[expose] public section
open Finset
namespace Curvy.CompanionSieve
noncomputable section

def length (n : ℕ) := 4 ^ n.primeFactors.card

def test (s : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ s, (1 - if p ∣ n then (1 : ℝ) else 0)

def density (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 - (p : ℝ)⁻¹)

def modulus (s : Finset ℕ) := ∏ p ∈ s, p

lemma modulus_pos {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) : 0 < modulus s :=
  Finset.prod_pos (fun p h => (hs p h).pos)

lemma indicators {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ s, if p ∣ n then (1 : ℝ) else 0) = if modulus s ∣ n then 1 else 0 := by
  by_cases h : ∀ p ∈ s, p ∣ n
  · have hd : modulus s ∣ n := prod_primes_dvd n (fun p hp => (hs p hp).prime) h
    rw [ite_eq_left hd]
    exact prod_eq_one fun p hp => ite_eq_left (h p hp)
  · push Not at h
    obtain ⟨p,hp,hn⟩ := h
    have hd : ¬ modulus s ∣ n := fun e =>
      hn (dvd_trans (dvd_prod_of_mem (fun i : ℕ => i) hp) e)
    rw [ite_eq_right hd]
    exact prod_eq_zero hp (ite_eq_right hn)

lemma count (d A L : ℕ) :
    (∑ n ∈ Ioc A (A+L), if d ∣ n then (1 : ℝ) else 0) =
      (((A+L)/d : ℕ) : ℝ) - ((A/d : ℕ) : ℝ) := by
  have sub : Ioc 0 A ⊆ Ioc 0 (A+L) := by
    intro n hn
    simp only [mem_Ioc] at *
    omega
  have eq : Ioc A (A+L) = Ioc 0 (A+L) \ Ioc 0 A := by
    ext n
    simp only [mem_Ioc,mem_sdiff]
    omega
  rw [eq, sum_sdiff_eq_sub sub]
  simp only [sum_boole, Nat.Ioc_filter_dvd_card_eq_div]

lemma rounding (d A L : ℕ) (hd : 0 < d) :
    |(((A+L)/d : ℕ) : ℝ) - ((A/d : ℕ) : ℝ) - L * (d:ℝ)⁻¹| < 1 := by
  have hx : (0:ℝ) < d := by exact_mod_cast hd
  have bound (n : ℕ) : (n:ℝ) / d < ((n / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hx]
    have hr := Nat.mod_lt n hd
    have he := Nat.mod_add_div n d
    rw [mul_comm d] at he
    have h : n < (n/d+1)*d := by rw [add_mul, one_mul]; omega
    exact_mod_cast h
  have low (n : ℕ) : ((n/d : ℕ) : ℝ) ≤ (n:ℝ) / d := Nat.cast_div_le
  have he : ((A+L:ℕ):ℝ) / d = (A:ℝ)/d + L * (d:ℝ)⁻¹ := by
    rw [Nat.cast_add, add_div, ← div_eq_mul_inv]
  rw [abs_lt]
  constructor <;> linarith only [low A, low (A+L), bound A, bound (A+L), he]

lemma discrepancy {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (A L : ℕ) :
    |(∑ n ∈ Ioc A (A+L), test s n) - (L:ℝ)*density s| < 2^s.card := by
  have expn (n : ℕ) : test s n =
      ∑ u ∈ s.powerset, (-1:ℝ)^u.card * (if modulus u ∣ n then 1 else 0) := by
    unfold test
    rw [prod_sub (fun _ => (1:ℝ)) (fun p => if p ∣ n then (1:ℝ) else 0)]
    apply sum_congr rfl
    intro u hu
    rw [prod_const_one, mul_one, indicators (fun p hp => hs p (mem_powerset.mp hu hp))]
  have expd : density s = ∑ u ∈ s.powerset, (-1:ℝ)^u.card * (modulus u:ℝ)⁻¹ := by
    unfold density
    rw [prod_sub (fun _ => (1:ℝ)) (fun p : ℕ => (p:ℝ)⁻¹)]
    simp only [prod_const_one, mul_one, modulus, Nat.cast_prod, prod_inv_distrib]
  simp_rw [expn]
  rw [sum_comm, expd, mul_sum, ← sum_sub_distrib]
  apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
  have one : (∑ _u ∈ s.powerset, (1:ℝ)) = 2^s.card := by simp
  rw [← one]
  apply sum_lt_sum_of_nonempty (powerset_nonempty s)
  intro u hu
  have hd := modulus_pos (s := u) (fun p hp => hs p (mem_powerset.mp hu hp))
  rw [← mul_sum, count, mul_left_comm (L:ℝ) ((-1:ℝ)^u.card), ← mul_sub,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact rounding _ _ _ hd

theorem short_interval {m : ℕ} (hm : 0 < m) (A : ℕ) :
    ∃ j : ℕ, 0 < j ∧ j ≤ length m ∧ Nat.Coprime (A+j) m := by
  let s := m.primeFactors
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hd : (1/2:ℝ)^s.card ≤ density s := by
    rw [← prod_const]
    apply prod_le_prod₀ (fun _ _ => by norm_num)
    intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
    have h' := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) h
    rw [one_div] at h'
    linarith
  have he : (2:ℝ)^s.card ≤ (length m:ℝ) * density s := by
    change (2:ℝ)^s.card ≤ ((4^s.card:ℕ):ℝ) * density s
    push_cast
    calc
      _ = (4:ℝ)^s.card * (1/2:ℝ)^s.card := by rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  by_contra! hf
  have zero : (∑ n ∈ Ioc A (A+length m), test s n) = 0 := by
    apply sum_eq_zero
    intro n hn
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hn
    have e := hf (n-A) (by omega) (by omega)
    rw [Nat.add_sub_of_le hl.le] at e
    obtain ⟨p,hp,hpn,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp e
    apply prod_eq_zero (show p ∈ s from Nat.mem_primeFactors.mpr ⟨hp,hpm,hm.ne'⟩)
    simp [hpn]
  have h := discrepancy hs A (length m)
  rw [zero, zero_sub, abs_neg] at h
  exact h.not_ge (he.trans (le_abs_self _))

/-- Shared conversion of exponential-in-support search lengths to subpower bounds. -/
theorem support_bound (base : ℝ) (hb : 1 ≤ base) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, base^n.primeFactors.card ≤ C * (ThreeSites.radical n:ℝ)^ε := by
  have hb0 : 0 < base := lt_of_lt_of_le zero_lt_one hb
  obtain ⟨B,hB⟩ := exists_nat_gt (base^ε⁻¹)
  refine ⟨base^B,by positivity,fun n => ?_⟩
  let s := n.primeFactors
  have small : (s.filter (· < B)).card ≤ B := by
    apply le_trans (b := (range B).card) _ (by simp)
    exact card_le_card fun i h => mem_range.mpr (mem_filter.mp h).2
  have loc (p : ℕ) (hp : p ∈ s) :
      base ≤ (if p < B then base else 1) * (p:ℝ)^ε := by
    split
    · exact le_mul_of_one_le_right hb0.le (Real.one_le_rpow
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) hε.le)
    · rw [one_mul]
      have hb : base^ε⁻¹ ≤ (p:ℝ) :=
        hB.le.trans (by exact_mod_cast (show B ≤ p by omega))
      exact (Real.rpow_inv_le_iff_of_pos hb0.le (by positivity) hε).mp hb
  calc
    _ = ∏ _p ∈ s, base := by rw [prod_const]
    _ ≤ ∏ p ∈ s, (if p < B then base else 1) * (p:ℝ)^ε :=
      prod_le_prod₀ (by intros;exact hb0.le) loc
    _ = base^(s.filter (· < B)).card * (ThreeSites.radical n:ℝ)^ε := by
      rw [prod_mul_distrib, ← prod_filter (· < B) (fun _ => base), prod_const,
        Real.finsetProd_rpow _ (fun p : ℕ => (p:ℝ)) (by intros; positivity)]
      simp only [ThreeSites.radical, Nat.cast_prod, s]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb small) (by positivity)

end
end Curvy.CompanionSieve
