module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Three logarithmic sites and the abc comparison

Use three points on a real line at each place. At infinity use logarithms.
At p use negative log absolute values, which reflect the usual log sites
and preserve all distances. Each local charge is a half-perimeter.
-/

@[expose] public section
noncomputable section
namespace Curvy.ThreeSites

def hp (x y z : ℝ) : ℝ := (|x-y| + |y-z| + |z-x|) / 2

def L (n : ℕ) : ℝ := Real.log n

/-- The third site is at the right end. This test uses distances only. -/
def interaction (x y z : ℝ) : Prop :=
  Real.exp (-|x-z|) + Real.exp (-|y-z|) = 1

theorem gap {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) :
    Real.exp (-|L a - L c|) = (a : ℝ) / c := by
  have h : L a ≤ L c := Real.log_le_log (by positivity) (by exact_mod_cast hac)
  have hc := ha.trans_le hac
  rw [abs_of_nonpos (sub_nonpos.mpr h), neg_neg, L, L, Real.exp_sub,
    Real.exp_log (by positivity), Real.exp_log (by positivity)]

theorem interaction_iff {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) (hbc : b ≤ c) :
    interaction (L a) (L b) (L c) ↔ a + b = c := by
  have hc := ha.trans_le hac
  rw [interaction, gap ha hac, gap hb hbc, ← add_div,
    div_eq_iff (by positivity : (c : ℝ) ≠ 0), one_mul]
  norm_cast

structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : 0 < a
  hb : 0 < b
  add : a + b = c
  cop : Nat.Coprime a b

def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p
def supportCost (n : ℕ) : ℝ := ∑ p ∈ n.primeFactors, L p

theorem support_log (n : ℕ) : supportCost n = L (radical n) := by
  unfold supportCost L radical
  rw [Nat.cast_prod, Real.log_prod]
  intro p h
  exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero

theorem support_le {n : ℕ} (hn : 0 < n) : supportCost n ≤ L n := by
  rw [support_log]
  have h := Nat.prod_primeFactors_dvd n
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_dvd_of_pos h hn)
    (by exact_mod_cast Nat.le_of_dvd hn h)

theorem support_mul_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    supportCost (m*n) ≤ supportCost m + supportCost n := by
  unfold supportCost
  rw [Nat.primeFactors_mul hm.ne' hn.ne', ← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)

def site (p n : ℕ) : ℝ := (n.factorization p : ℝ) * L p

lemma zero_or_zero {p m n : ℕ} (h : Nat.Coprime m n) (hp' : p.Prime) :
    site p m = 0 ∨ site p n = 0 := by
  by_cases hd : p ∣ m
  · have hnd : ¬ p ∣ n := fun he => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp',hd,he⟩) h
    right
    simp [site, Nat.factorization_eq_zero_of_not_dvd hnd]
  · left
    simp [site, Nat.factorization_eq_zero_of_not_dvd hd]

lemma sparse_hp {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (xy : x = 0 ∨ y = 0) (yz : y = 0 ∨ z = 0) (xz : x = 0 ∨ z = 0) :
    hp x y z = x+y+z := by
  rcases xy with rfl | rfl
  · rcases yz with rfl | rfl
    · simp [hp, abs_of_nonneg hz]
    · simp [hp, abs_of_nonneg hy]
  · rcases xz with rfl | rfl
    · simp [hp, abs_of_nonneg hz]
    · simp [hp, abs_of_nonneg hx]

namespace Triple
variable (t : Triple)

def N := t.a * t.b * t.c
def H := L t.c
def arch := hp (L t.a) (L t.b) (L t.c)
def wire (p : ℕ) := hp (site p t.a) (site p t.b) (site p t.c)
def full := ∑ p ∈ t.N.primeFactors, t.wire p
def first := ∑ p ∈ t.N.primeFactors, min (L p) (t.wire p)
def total := t.full + t.arch

lemma hc : 0 < t.c := t.add ▸ Nat.add_pos_left t.ha _
lemma hN : 0 < t.N := Nat.mul_pos (Nat.mul_pos t.ha t.hb) t.hc

theorem wire_eq {p : ℕ} (hp' : p.Prime) : t.wire p = site p t.N := by
  have hac : Nat.Coprime t.a t.c := by rw [← t.add, Nat.coprime_self_add_right]; exact t.cop
  have hbc : Nat.Coprime t.b t.c := by rw [← t.add, Nat.coprime_add_self_right]; exact t.cop.symm
  have nn (n : ℕ) : 0 ≤ site p n :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  rw [wire, sparse_hp (nn _) (nn _) (nn _) (zero_or_zero t.cop hp')
    (zero_or_zero hbc hp') (zero_or_zero hac hp')]
  simp only [site, N, Nat.factorization_mul (Nat.mul_pos t.ha t.hb).ne' t.hc.ne',
    Nat.factorization_mul t.ha.ne' t.hb.ne', Finsupp.add_apply, Nat.cast_add, add_mul]

theorem first_eq : t.first = supportCost t.N := by
  apply Finset.sum_congr rfl
  intro p h
  have hp' := Nat.prime_of_mem_primeFactors h
  have h1 : 1 ≤ (t.N.factorization p : ℝ) := by
    exact_mod_cast hp'.factorization_pos_of_dvd t.hN.ne' (Nat.dvd_of_mem_primeFactors h)
  rw [t.wire_eq hp', site, L, min_eq_left (le_mul_of_one_le_left (Real.log_natCast_nonneg p) h1)]

theorem full_eq : t.full = L t.N := by
  unfold full L
  rw [Real.log_nat_eq_sum_factorization]
  apply Finset.sum_congr rfl
  intro p h
  exact t.wire_eq (Nat.prime_of_mem_primeFactors h)


lemma hp_balance {x y z : ℝ} (hx : x ≤ z) (hy : y ≤ z) :
    hp x y z + x + y = z + max x y := by
  unfold hp
  rw [abs_of_nonpos (sub_nonpos.mpr hy), abs_of_nonneg (sub_nonneg.mpr hx)]
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]
    ring

lemma a_le : t.a ≤ t.c := by rw [← t.add]; exact Nat.le_add_right _ _
lemma b_le : t.b ≤ t.c := by rw [← t.add]; exact Nat.le_add_left _ _

theorem total_eq : t.total = 2 * t.H + max (L t.a) (L t.b) := by
  have ha : (0:ℝ) < t.a := by exact_mod_cast t.ha
  have hb : (0:ℝ) < t.b := by exact_mod_cast t.hb
  have hc : (0:ℝ) < t.c := by exact_mod_cast t.hc
  have ham : L t.a ≤ L t.c := Real.log_le_log ha (by exact_mod_cast t.a_le)
  have hbm : L t.b ≤ L t.c := Real.log_le_log hb (by exact_mod_cast t.b_le)
  have hn : L t.N = L t.a + L t.b + L t.c := by
    simp only [N, L, Nat.cast_mul, Real.log_mul (mul_pos ha hb).ne' hc.ne',
      Real.log_mul ha.ne' hb.ne']
  rw [total, t.full_eq, hn, arch, H]
  linarith only [hp_balance ham hbm]

theorem sandwich : 3*t.H - L 2 ≤ t.total ∧ t.total ≤ 3*t.H := by
  have ha : (0:ℝ) < t.a := by exact_mod_cast t.ha
  have hb : (0:ℝ) < t.b := by exact_mod_cast t.hb
  have hm : (0:ℝ) < max (t.a : ℝ) t.b := lt_of_lt_of_le ha (le_max_left _ _)
  have upper : max (L t.a) (L t.b) ≤ L t.c :=
    max_le (Real.log_le_log ha (by exact_mod_cast t.a_le))
      (Real.log_le_log hb (by exact_mod_cast t.b_le))
  have hc : (t.c : ℝ) ≤ 2 * max (t.a : ℝ) t.b := by
    rw [← t.add, Nat.cast_add, two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hh : L t.c ≤ L 2 + max (L t.a) (L t.b) := by
    have h := Real.log_le_log (by exact_mod_cast t.hc : (0:ℝ) < t.c) hc
    rw [Real.log_mul (by norm_num) hm.ne'] at h
    have eq : Real.log (max (t.a : ℝ) t.b) = max (L t.a) (L t.b) := by
      rcases le_total (t.a : ℝ) t.b with h' | h'
      · rw [max_eq_right h', max_eq_right (show L t.a ≤ L t.b from Real.log_le_log ha h')]
        rfl
      · rw [max_eq_left h', max_eq_left (show L t.b ≤ L t.a from Real.log_le_log hb h')]
        rfl
    rw [eq] at h
    simpa only [L, Nat.cast_ofNat] using h
  rw [t.total_eq, H]
  constructor <;> linarith only [upper, hh]

/-- Fixed-slope equivalence with the logarithmic form of abc. No bound is assumed globally. -/
theorem comparison_iff (r : ℝ) :
    (∃ K : ℝ, ∀ u : Triple, u.total / 3 ≤ r * u.first + K) ↔
    (∃ B : ℝ, ∀ u : Triple, u.H ≤ r * L (radical u.N) + B) := by
  constructor
  · rintro ⟨K, h⟩
    refine ⟨K + L 2 / 3, fun u => ?_⟩
    have e := h u
    rw [u.first_eq, support_log] at e
    linarith only [e, u.sandwich.1]
  · rintro ⟨B, h⟩
    refine ⟨B, fun u => ?_⟩
    rw [u.first_eq, support_log]
    linarith only [h u, u.sandwich.2]

end Triple

/-- A family with high repetition at a single prime. -/
def dyadic (n : ℕ) : Triple where
  a := 1
  b := 2^(n+1) - 1
  c := 2^(n+1)
  ha := by decide
  hb := by have := Nat.one_lt_two_pow (Nat.succ_ne_zero n); omega
  add := by have := Nat.one_lt_two_pow (Nat.succ_ne_zero n); omega
  cop := Nat.coprime_one_left _

theorem dyadic_first (n : ℕ) : (dyadic n).first ≤ (dyadic n).H + L 2 := by
  let u := dyadic n
  have hh : L u.b ≤ L u.c :=
    Real.log_le_log (by exact_mod_cast u.hb) (by exact_mod_cast u.b_le)
  have eq : supportCost u.c = L 2 := by
    change (∑ p ∈ (2^(n+1) : ℕ).primeFactors, L p) = L 2
    rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) Nat.prime_two, Finset.sum_singleton]
  have hN : u.N = u.b * u.c := by change 1 * u.b * u.c = _; rw [one_mul]
  change u.first ≤ u.H + L 2
  rw [u.first_eq, hN]
  exact (support_mul_le u.hb u.hc).trans
    (add_le_add ((support_le u.hb).trans hh) eq.le)

/-- Raw all-place cost cannot have slope below three against primitive support. -/
theorem raw_obstruction (r K : ℝ) (hr : 0 ≤ r) (hr3 : r < 3) :
    ∃ n : ℕ, r * (dyadic n).first + K < (dyadic n).total := by
  have h2 : 0 < L 2 := Real.log_pos (by norm_num)
  have hd : 0 < (3-r)*L 2 := mul_pos (by linarith) h2
  obtain ⟨n, hn⟩ := exists_nat_gt (((r+1)*L 2 + K) / ((3-r)*L 2))
  have h := (div_lt_iff₀ hd).mp hn
  have height : (dyadic n).H = (n+1 : ℝ) * L 2 := by
    change Real.log ((2^(n+1) : ℕ) : ℝ) = _
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
    rfl
  refine ⟨n, ?_⟩
  have hfirst := mul_le_mul_of_nonneg_left (dyadic_first n) hr
  have htotal := (dyadic n).sandwich.1
  rw [height] at hfirst htotal
  linarith only [hfirst, htotal, hd, h]


/-- A multiplicative comparison using exactly the usual integer abc constant.
The two implications may use different constants. -/
theorem wire_iff_power (r : ℝ) :
    (∃ K : ℝ, ∀ u : Triple, u.total / 3 ≤ r * u.first + K) ↔
    (∃ C : ℝ, 0 < C ∧ ∀ u : Triple,
      (u.c : ℝ) ≤ C * (radical u.N : ℝ) ^ r) := by
  rw [Triple.comparison_iff]
  have step (u : Triple) (C : ℝ) (hc : 0 < C) :
      (u.c : ℝ) ≤ C * (radical u.N : ℝ) ^ r ↔ u.H ≤ r * L (radical u.N) + Real.log C := by
    have hu : (0:ℝ) < u.c := by exact_mod_cast u.hc
    have hd : (0:ℝ) < radical u.N := by
      exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd u.N) u.hN
    have he := Real.rpow_pos_of_pos hd r
    rw [← Real.log_le_log_iff hu (mul_pos hc he), Real.log_mul hc.ne' he.ne',
      Real.log_rpow hd, add_comm (Real.log C)]
    rfl
  constructor
  · rintro ⟨B, h⟩
    refine ⟨Real.exp B, Real.exp_pos B, fun u => (step u _ (Real.exp_pos B)).mpr ?_⟩
    rw [Real.log_exp]
    exact h u
  · rintro ⟨C,hc,h⟩
    exact ⟨Real.log C, fun u => (step u C hc).mp (h u)⟩

/-- The whole middle site is invisible to the real half-perimeter. -/
lemma middle {m : ℕ} (hm : 0 < m) (hl : m ≤ 25) : hp (L 1) (L m) (L 25) = L 25 := by
  have h1 : L 1 = 0 := by simp [L]
  have h2 : L m ≤ L 25 := Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hl)
  have h3 : L 1 ≤ L m := h1 ▸ (show 0 ≤ L m from Real.log_natCast_nonneg m)
  have e := Triple.hp_balance (h3.trans h2) h2
  rw [max_eq_right h3] at e
  linarith

/-- A control with identical labelled supports, identical outer sites and
identical real half-perimeter. Even the coarse test m ≤ 25 ≤ 2m holds for both.
Only one of the two ordered triples satisfies the interaction. -/
theorem collision :
    (24 : ℕ).primeFactors = (18 : ℕ).primeFactors ∧
    hp (L 1) (L 24) (L 25) = hp (L 1) (L 18) (L 25) ∧
    interaction (L 1) (L 24) (L 25) ∧ ¬ interaction (L 1) (L 18) (L 25) := by
  refine ⟨?_, (middle (m := 24) (by decide) (by decide)).trans
    (middle (m := 18) (by decide) (by decide)).symm, ?_, ?_⟩
  · rw [show (24 : ℕ) = 2^3 * 3 by decide, show (18 : ℕ) = 2 * 3^2 by decide,
      Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow 2 (by decide), Nat.primeFactors_pow 3 (by decide)]
  · rw [interaction_iff (by decide) (by decide) (by decide) (by decide)]
  · rw [interaction_iff (by decide) (by decide) (by decide) (by decide)]
    decide


/-- The signed error in the distance test, normalized by the largest site. -/
def deficit (a b c : ℕ) :=
  1 - (Real.exp (-|L a - L c|) + Real.exp (-|L b - L c|))

lemma deficit_one {b c : ℕ} (hb : 0 < b) (hbc : b ≤ c) :
    deficit 1 b c = 1 - (1 + (b : ℝ)) / c := by
  rw [deficit, gap (by decide : 0 < 1) (hb.trans_le hbc), gap hb hbc, ← add_div,
    Nat.cast_one]

lemma strict_gap {n m : ℕ} (hn : 0 < n) (hm : 1 < m) : 1 + n^m < (n+1)^m := by
  cases m with
  | zero => omega
  | succ k =>
    have h := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left (Nat.lt_succ_self n) (show k ≠ 0 by omega)) hn
    change n ^ k * n < (n + 1) ^ k * n at h
    have h1 := Nat.one_le_pow k (n+1) (by omega)
    rw [pow_succ, pow_succ, Nat.mul_add, Nat.mul_one]
    omega

/-- Bernoulli's inequality controls the relative defect for adjacent powers. -/
lemma gap_bound {n m : ℕ} (hn : 0 < n) (hm : 1 < m) :
    0 < deficit 1 (n^m) ((n+1)^m) ∧
    deficit 1 (n^m) ((n+1)^m) ≤ (m : ℝ) / (n+1) := by
  have hs := strict_gap hn hm
  rw [deficit_one (Nat.pow_pos hn) (by omega)]
  constructor
  · exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast hs))
  push_cast
  have h0 : 0 < (n : ℝ)+1 := by positivity
  have he : (n : ℝ) / (n+1) = 1 + (-(1 / (n+1))) := by
    apply (div_eq_iff h0.ne').mpr
    rw [add_mul, neg_mul, div_mul_cancel₀ _ h0.ne']
    ring
  have hl : -2 ≤ -(1 / ((n:ℝ)+1)) := by
    have h1 : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_one h0).mpr (by simp)
    linarith
  have hh := one_add_mul_le_pow hl m
  rw [← he, div_pow, mul_neg, ← mul_div_assoc, mul_one] at hh
  rw [add_div]
  linarith only [hh, show 0 ≤ 1 / ((n:ℝ)+1)^m by positivity]

/-- For every positive tolerance and every proposed linear budget, positive
pairwise coprime near-solutions can break it. The first entry is 1.
The quantifier on K allows an arbitrarily large positive excess. -/
theorem near_failure (η r K : ℝ) (heta : 0 < η) (hr : 0 ≤ r) :
    ∃ b c : ℕ, 0 < b ∧ 1+b < c ∧ Nat.Coprime b c ∧
      0 < deficit 1 b c ∧ deficit 1 b c < η ∧
      r * supportCost (1*b*c) + K < L c := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (2*r))
  have hm1 : 1 < m := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hm)
  have hd : 0 < (m:ℝ) - 2*r := sub_pos.mpr (lt_of_le_of_lt (le_max_right _ _) hm)
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((m:ℝ) / η) (Real.exp (K / (m - 2*r))))
  have hsize := lt_of_le_of_lt (le_max_left _ _) hn
  have hlog := lt_of_le_of_lt (le_max_right _ _) hn
  have hn' : 0 < n := by exact_mod_cast ((Real.exp_pos _).trans hlog)
  have hne : m ≠ 0 := by omega
  have he : Nat.Coprime n (n+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hb := gap_bound hn' hm1
  refine ⟨n^m, (n+1)^m, Nat.pow_pos hn', strict_gap hn' hm1, he.pow m m, hb.1,
    hb.2.trans_lt ?_, ?_⟩
  · apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ heta).mp (lt_trans hsize (lt_add_one _))
  have cut : K < (m - 2*r) * L (n+1) := by
    rw [mul_comm, ← div_lt_iff₀ hd, L, Real.lt_log_iff_exp_lt (by positivity)]
    push_cast
    exact lt_trans hlog (lt_add_one _)
  have cost : supportCost (1*n^m*(n+1)^m) ≤ 2 * L (n+1) := by
    rw [one_mul, two_mul]
    apply (support_mul_le (Nat.pow_pos hn') (Nat.pow_pos (Nat.succ_pos n))).trans
    have e (k : ℕ) : supportCost (k^m) = supportCost k := by
      rw [supportCost, Nat.primeFactors_pow k hne, supportCost]
    rw [e, e]
    exact add_le_add ((support_le hn').trans (Real.log_le_log (by exact_mod_cast hn')
      (by exact_mod_cast n.le_succ))) (support_le (Nat.succ_pos n))
  have eq : L ((n+1)^m) = (m:ℝ) * L (n+1) := by rw [L, Nat.cast_pow, Real.log_pow]; rfl
  rw [eq]
  linarith only [cut, mul_le_mul_of_nonneg_left cost hr]


namespace Triple

/-- The exact relation bounds the product from below, even when a = 1. -/
lemma lower_product (u : Triple) : (u.c - 1) * u.c ≤ u.N := by
  apply Nat.mul_le_mul_right
  have ha := u.ha
  have hb := u.hb
  have h := u.add
  by_cases h1 : u.a = 1
  · rw [h1, one_mul]
    omega
  by_cases h2 : u.b = 1
  · rw [h2, mul_one]
    omega
  have := Nat.add_le_mul (show 2 ≤ u.a by omega) (show 2 ≤ u.b by omega)
  omega

/-- A sufficient condition for the strong unit-multiplier bound. -/
theorem unit_of_balance (u : Triple) (h : u.N ≤ (radical u.N)^2) :
    u.c ≤ radical u.N := by
  by_contra! hx
  have hl : radical u.N ≤ u.c - 1 := by omega
  have hh : 0 < u.c - 1 := by
    have := u.ha
    have := u.hb
    have := u.add
    omega
  have lt : (radical u.N)^2 < (u.c-1)*u.c := by
    rw [pow_two]
    exact (Nat.mul_le_mul_right _ hl).trans_lt (Nat.mul_lt_mul_of_pos_left hx hh)
  exact lt.not_ge (u.lower_product.trans h)

/-- With no prime visited more than twice, the first-layer budget suffices. -/
theorem unit_of_depth_two (u : Triple)
    (h : ∀ p ∈ u.N.primeFactors, u.N.factorization p ≤ 2) :
    u.c ≤ radical u.N := by
  apply unit_of_balance
  calc
    u.N = ∏ p ∈ u.N.primeFactors, p ^ u.N.factorization p :=
      Nat.prod_primeFactors_pow_factorization u.hN.ne'
    _ ≤ ∏ p ∈ u.N.primeFactors, p ^ 2 := by
      apply Finset.prod_le_prod
      intro p hp'
      exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp').pos (h p hp')
    _ = (radical u.N)^2 := Finset.prod_pow _ _ _

end Triple

end Curvy.ThreeSites
