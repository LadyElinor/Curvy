module

public import Curvy.PrimeOrders.LocalArithmetic
public import Curvy.PrimeOrders.Total

/-! # From isolated integrals to the arithmetic comparison

The left side of the open comparison is a sum over actual p-adic fibres
at good primes. We retain the improvement at all measured primes and
the additional gain at the first step past order four. An upper bound
on the global sum, including the corrections at two and three, is still
required. The other readings remain independent hypotheses.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX
open ThreeSites Isolated Finset

/-- The log of the product of good primes of order at least k. -/
def support (k n : ℕ) := ∑ p ∈ n.primeFactors,
  if 5 ≤ p ∧ k ≤ n.factorization p then L p else 0

theorem support_nonneg (k n : ℕ) : 0 ≤ support k n := by
  apply sum_nonneg
  intro p _
  split
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

def measured (t : Triple) := ∑ p ∈ t.c.primeFactors, mainTerm t p * L p
def side (t : Triple) (n : ℕ) := ∑ p ∈ n.primeFactors, sideTerm t p * L p
def combined (t : Triple) := measured t + side t t.a + side t t.b

theorem side_sum (t : Triple) {n : ℕ} (hs : n = t.a ∨ n = t.b)
    (hf : Full 3 n) : side t n = -(σ n)/24 := by
  have hn : n ≠ 0 := hs.elim (fun h => h ▸ t.ha.ne') (fun h => h ▸ t.hb.ne')
  rw [side,σ_sum hn,← sum_neg_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro p hd
  rw [side_eq t hs hf hd]
  split <;> ring

/-- Keep a common margin at orders three and four. Starting at five,
also retain the larger first increment before using the limiting slope. -/
theorem margin {p m : ℕ} (hp : 5 ≤ p) (hm : 3 ≤ m) :
    price p m + (slope-0.1162675)*((m-4:ℕ):ℝ) + 0.0000184 +
        (if 5 ≤ m then 0.0073555 else 0) ≤ mean m := by
  by_cases h : m = 3
  · subst m
    norm_num [price,not_lt.mpr hp]
    linarith [three.1]
  have hm' : 4 ≤ m := by omega
  simp only [price,not_lt.mpr hp,h,↓reduceIte,min_eq_right hm',Nat.cast_sub hm']
  push_cast
  rcases hm'.eq_or_lt with rfl|h'
  · norm_num
    linarith [four.1]
  have h₅ : 5 ≤ m := by omega
  rw [ite_eq_left h₅]
  have hstep : ((m:ℝ)-5)*slope ≤ mean m - mean 5 := by
    rcases h₅.eq_or_lt with rfl|hlt
    · simp
    · exact (increment (by norm_num) (by exact_mod_cast hlt)).le
  linarith only [hstep,five.1,slope_range.2]

theorem measured_lower (t : Triple) (hf : Full 3 t.c) :
    bill t.c + (slope-0.1162675)*tail t.c + 0.0000184*support 3 t.c +
        0.0073555*support 5 t.c ≤ measured t := by
  rw [bill,tail,support,support,measured,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro p hd
  have hm := hf p hd
  rcases lt_or_ge p 5 with hp|hp
  · simp [mainTerm,price,hp,not_le.mpr hp]
  rw [main_eq t (Nat.prime_of_mem_primeFactors hd) hp hm]
  have h := mul_le_mul_of_nonneg_right (margin hp hm) (Real.log_natCast_nonneg p)
  simp only [hp,hm,true_and,↓reduceIte,L]
  split <;> rename_i hs <;> simp only [hs,↓reduceIte] at h <;> linarith

def credit (t : Triple) :=
  (slope-0.10729)*tail t.c + 0.0000184*support 3 t.c + 0.0073555*support 5 t.c

theorem credit_nonneg (t : Triple) : 0 ≤ credit t :=
  add_nonneg (add_nonneg
    (mul_nonneg (by linarith [slope_range.1]) (tail_nonneg _))
    (mul_nonneg (by norm_num) (support_nonneg _ _)))
    (mul_nonneg (by norm_num) (support_nonneg _ _))

theorem combined_lower (t : Triple) (hf : ThreeFull t) :
    0.10729*t.H - 0.00720*σ t.c + credit t - (σ t.a+σ t.b)/24 ≤ combined t := by
  have h := measured_lower t hf.2.2
  rw [bill_eq t.hc.ne'] at h
  rw [combined,side_sum t (Or.inl rfl) hf.1,side_sum t (Or.inr rfl) hf.2.1,credit]
  change 0.10729*L t.c - _ + _ - _ ≤ _
  linarith only [h]

/-- A missing global comparison on the optimized local tests, with
the reference small-prime rates included on the left. -/
def Upper (t : Triple) : Prop :=
  combined t < t.H/12 + (0.6785 - saving t.c)

variable {t : Triple}

theorem rated (hf : ThreeFull t) (hu : Upper t) : Rated t := by
  unfold Rated
  unfold Upper at hu
  rw [combined,side_sum t (Or.inl rfl) hf.1,side_sum t (Or.inr rfl) hf.2.1] at hu
  have h := measured_lower t hf.2.2
  have h₁ := mul_nonneg (by linarith [slope_range.1] : 0 ≤ slope-0.1162675) (tail_nonneg t.c)
  linarith only [hu,h,h₁,support_nonneg 3 t.c,support_nonneg 5 t.c]

theorem total_integrated (hs : t.a ≤ t.b) (hf : ThreeFull t)
    (hr : OtherReadings t) (hu : Upper t) : TotalLog t (credit t) := by
  apply total_credit hs hr (credit_nonneg t)
  unfold Xread
  unfold Upper at hu
  linarith only [combined_lower t hf,hu,σ_triple t,show t.H = L t.c from rfl]

/-- A rounded version with a separate contribution at the fifth layer. -/
theorem height (hs : t.a ≤ t.b) (hf : ThreeFull t)
    (hr : OtherReadings t) (hu : Upper t) :
    t.H + 0.00224732825*tail t.c + 0.0000046*support 3 t.c + 0.001838875*support 5 t.c <
      42*Real.log 2 + (17550000/4362877)*L (P t.N) := by
  have h := total_integrated hs hf hr hu
  unfold TotalLog credit σ at h
  have hn := mul_le_mul_of_nonneg_right slope_range.1.le (tail_nonneg t.c)
  linarith only [h,hn]

end Curvy.PrimeOrders.LocalX
end
