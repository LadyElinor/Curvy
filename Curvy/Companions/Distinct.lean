module

public import Curvy.Companions.MinimumGap

/-! # Six distinct labels force a large gap at independent levels

Let t = 2^(n+2). For (a,b,d) = (t²,1,2t) the total is (t+1)².
The inner determinants have the form 2u = t²h, v = tj. The outer
left determinant is divisible by t+1, forcing t+1 to divide h+2j.
Both h and j are positive, independent of any comparison of levels.
-/

@[expose] public section
namespace Curvy.Companions.Distinct
open ThreeSites
noncomputable section

def scale (n : ℕ) := 2^(n+2)

theorem four_le (n : ℕ) : 4 ≤ scale n := by
  unfold scale
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left 2 n)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

private lemma odd_square (n : ℕ) : ¬ 2 ∣ scale n ^ 2 + 1 := by
  have h : 2 ∣ scale n ^ 2 := dvd_pow (dvd_pow_self 2 (by omega : n+2 ≠ 0)) (by decide)
  omega

def chain (n : ℕ) : Chain where
  a := scale n ^ 2
  b := 1
  d := 2 * scale n
  ha := by have := scale_pos n; positivity
  hb := Nat.one_pos
  hd := by have := scale_pos n; positivity
  ab := Nat.coprime_one_right _
  bd := Nat.coprime_one_left _
  cd := by
    rw [scale, ← pow_succ', Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (odd_square n)
  ae := by
    rw [Nat.coprime_pow_left_iff (by decide), scale, Nat.coprime_pow_left_iff (by omega)]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)

theorem distinct (n : ℕ) : (chain n).sixDistinct := by
  have ht := four_le n
  have h : 1 + 2*scale n < scale n ^ 2 := by nlinarith
  simp [Chain.sixDistinct, chain]
  omega

theorem total (t : ℕ) : t^2 + 1 + 2*t = (t+1)^2 := by ring

private theorem radical_pow (n : ℕ) (hn : n ≠ 0) : radical (2^n) = 2 := by
  rw [radical, Nat.primeFactors_pow _ hn, Nat.prime_two.primeFactors, Finset.prod_singleton]

theorem first_layer (n : ℕ) : 2 * layer (scale n ^ 2) = scale n ^ 2 := by
  have h : radical (scale n ^ 2) = 2 := by
    unfold scale
    rw [← pow_mul, radical_pow _ (by omega)]
  exact (congrArg (fun a => a * layer (scale n ^ 2)) h.symm).trans (layer_factor _)

theorem last_layer (n : ℕ) : layer (2 * scale n) = scale n := by
  have h : radical (2 * scale n) = 2 := by
    unfold scale
    rw [← pow_succ', radical_pow _ (by omega)]
  apply Nat.mul_left_cancel (by decide : 0 < 2)
  simpa only [h] using layer_factor (2 * scale n)

theorem square_layer (a : ℕ) : a ∣ layer (a^2) := by
  have h : radical (a^2) = radical a := by
    unfold radical
    rw [Nat.primeFactors_pow _ (by decide)]
  rw [layer, h, sq, Nat.mul_div_assoc a (show radical a ∣ a from Nat.prod_primeFactors_dvd _)]
  exact dvd_mul_right _ _

variable {n : ℕ} {m : Profile}

/-- Only the inner two faces and the outer left face are needed. -/
theorem restrictions (hm : m.positive) (ha : (chain n).admissible m)
    (hb : (chain n).balanced m) :
    ∃ h j : ℕ, 0 < h ∧ 0 < j ∧ 2*m.u = scale n ^ 2*h ∧ m.v = scale n*j ∧
      scale n + 1 ∣ h + 2*j := by
  let t := scale n
  obtain ⟨hu,hv,hw,_⟩ := ha
  rw [layers] at hu hv hw
  have au : layer (t^2) ∣ m.u :=
    dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hu
  have dv : layer (2*t) ∣ m.v :=
    dvd_trans (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)) hv
  have fw : layer (t^2+1+2*t) ∣ m.w := dvd_trans (dvd_mul_left _ _) hw
  rw [total] at fw
  have houter := dvd_trans (square_layer (t+1)) fw
  obtain ⟨h,he⟩ := au
  have u : 2*m.u = t^2*h := by rw [he, ← mul_assoc, first_layer]
  rw [last_layer] at dv
  obtain ⟨j,v⟩ := dv
  refine ⟨h,j,Nat.pos_of_ne_zero (fun hz => hm.1.ne' (by rw [he,hz,mul_zero])),
    Nat.pos_of_ne_zero (fun hz => hm.2.1.ne' (by rw [v,hz,mul_zero])),u,v,?_⟩
  have eq : 1*m.w = 2*t*m.u + (t^2+1)*m.v := hb.1
  rw [one_mul, mul_comm 2 t, mul_assoc t 2, u, v] at eq
  have hdiv : t+1 ∣ t^2*h + (t^2+1)*j := by
    have co : (t+1).Coprime t := by
      rw [Nat.coprime_self_add_left]
      exact Nat.coprime_one_left _
    apply co.dvd_of_dvd_mul_left
    convert houter using 1
    rw [eq]
    ring
  have id : (t^2*h + (t^2+1)*j) + (t+1)*(h+j) = (t+1)*(t*(h+j)) + (h+2*j) := by ring
  have hd := dvd_add hdiv (dvd_mul_right (t+1) (h+j))
  rw [id, Nat.dvd_add_right (dvd_mul_right _ _)] at hd
  exact hd

theorem scaled_span {x y z h j : ℕ} (hr : (chain n).realizes m x y z)
    (u : 2*m.u = scale n ^ 2*h) (v : m.v = scale n*j) :
    (chain n).span x z = ((h:ℝ)+j)/2 := by
  have tu : 2*(m.u:ℝ) = (scale n : ℝ)^2*h := by exact_mod_cast u
  have tv : (m.v:ℝ) = (scale n : ℝ)*j := by exact_mod_cast v
  rw [Chain.span_formula _ hr]
  simp only [chain, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  have ht := scale_pos n
  rw [tv]
  field_simp
  linarith only [tu]

/-- Lower bound before imposing primitivity on the companion. -/
theorem bound {x y z : ℕ} (hm : m.positive) (hr : (chain n).realizes m x y z)
    (hu : (chain n).reuses x y z) :
    ((scale n : ℝ) + 2) / 4 ≤ (chain n).span x z := by
  obtain ⟨h,j,hh,hj,u,v,hd⟩ := restrictions hm (hr.reuse_iff.mp hu) hr.balance
  have hn := Nat.le_of_dvd (by omega : 0 < h+2*j) hd
  have lo : scale n + 2 ≤ 2*(h+j) := by omega
  rw [scaled_span hr u v]
  have hreal : (scale n:ℝ)+2 ≤ 2*((h:ℝ)+j) := by exact_mod_cast lo
  linarith only [hreal]

theorem minimum_bound (n : ℕ) : ((scale n:ℝ)+2)/4 ≤ (chain n).gap := by
  obtain ⟨_,_,_,_,hm,_,_,_,hr,hu,_,e⟩ := (chain n).gap_isLeast.1
  rw [← e]
  exact bound hm hr hu

/-- An integer with exactly the prime support of the six labels. -/
def cover (t : ℕ) := 2 * (t^2+1) * (1+2*t) * (t+1)

theorem support_eq (n : ℕ) : (chain n).support = radical (cover (scale n)) := by
  let t := scale n
  have ht : 0 < t := scale_pos n
  have endpoints : (t^2 * 1 * (2*t)).primeFactors = Nat.primeFactors 2 := by
    rw [mul_one, Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_pow _ (by decide), Nat.primeFactors_mul (by decide) ht.ne']
    have he : t.primeFactors = Nat.primeFactors 2 := Nat.primeFactors_pow _ (by omega : n+2 ≠ 0)
    rw [he, Finset.union_idempotent, Finset.union_idempotent]
  have he :
      (t^2 * 1 * (2*t) * (t^2+1) * (1+2*t) * (t^2+1+2*t)).primeFactors =
      (2 * (t^2+1) * (1+2*t) * (t+1)).primeFactors := by
    rw [total]
    simp only [Nat.primeFactors_mul (by positivity : t^2*1*(2*t)*(t^2+1)*(1+2*t) ≠ 0)
        (by positivity : (t+1)^2 ≠ 0),
      Nat.primeFactors_mul (by positivity : 2*(t^2+1)*(1+2*t) ≠ 0) (by positivity : t+1 ≠ 0),
      Nat.primeFactors_mul (by positivity : t^2*1*(2*t)*(t^2+1) ≠ 0) (by positivity : 1+2*t ≠ 0),
      Nat.primeFactors_mul (by positivity : 2*(t^2+1) ≠ 0) (by positivity : 1+2*t ≠ 0),
      Nat.primeFactors_mul (by positivity : t^2*1*(2*t) ≠ 0) (by positivity : t^2+1 ≠ 0),
      Nat.primeFactors_mul (by decide : 2 ≠ 0) (by positivity : t^2+1 ≠ 0),
      endpoints, Nat.primeFactors_pow (t+1) (by decide : 2 ≠ 0)]
  change radical (t^2*1*(2*t)*(t^2+1)*(1+2*t)*(t^2+1+2*t)) = _
  rw [radical,he]
  rfl

theorem cover_bound {t : ℕ} (ht : 0 < t) : cover t ≤ 24*t^4 := by
  unfold cover
  calc
    _ ≤ 2 * (2*t^2) * (3*t) * (2*t) := by
      have : 0 < t^2 := by positivity
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
        (by omega)) (by omega)
    _ = 24*t^4 := by ring

theorem support (n : ℕ) : (chain n).support ≤ 24 * scale n ^ 4 := by
  rw [support_eq]
  exact (Nat.le_of_dvd (by unfold cover; positivity) (Nat.prod_primeFactors_dvd _)).trans
    (cover_bound (scale_pos n))

/-- Repeated cubing supplies an unbounded repeated factor of t+1. -/
theorem cubic (k : ℕ) : 3^(k+1) ∣ 2^(3^k) + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    let x : ℕ := 2^(3^k)
    have h3 : 3 ∣ x+1 := dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero k)) ih
    have hc : 3 ∣ x^2 + 1 - x := by
      obtain ⟨a,ha⟩ := h3
      have e : x^2+1 + (x+1) = 3*(a*x)+2 := by
        linarith only [congrArg (fun z => z*x) ha]
      omega
    rw [pow_succ 3 (k+1), pow_succ 3 k, pow_mul]
    have eq : x^3+1 = (x+1)*(x^2+1-x) := by
      rw [Nat.mul_sub, ← Nat.add_sub_cancel (x^3+1) ((x+1)*x)]
      congr 1
      ring
    rw [eq]
    exact Nat.mul_dvd_mul ih hc

private lemma discard {M k : ℕ} (hM : 0 < M) (h : 3^(k+1) ∣ M) :
    3^k * radical M ≤ M := by
  obtain ⟨b,rfl⟩ := h
  have hb : 0 < b := Nat.pos_of_mul_pos_left hM
  have hr : radical (3^(k+1)*b) = radical (3*b) := by
    unfold radical
    rw [Nat.primeFactors_mul (by positivity) hb.ne',
      Nat.primeFactors_pow _ (Nat.succ_ne_zero k), Nat.primeFactors_mul (by decide) hb.ne']
  rw [hr, pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _))

/-- A subsequence improves the support bound by the unbounded factor 3^k. -/
theorem support_saving (k : ℕ) :
    ∃ n, 3^k * (chain n).support ≤ 24 * scale n ^ 4 := by
  let n := 3^(k+1)-2
  have h : 2 ≤ (3:ℕ)^(k+1) :=
    (by decide : 2 ≤ 3).trans (Nat.le_self_pow (Nat.succ_ne_zero k) 3)
  have he : scale n = 2^(3^(k+1)) := by rw [scale, Nat.sub_add_cancel h]
  have hd : 3^(k+1) ∣ scale n + 1 := by
    rw [he]
    exact dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) (cubic (k+1))
  refine ⟨n,?_⟩
  rw [support_eq]
  apply le_trans _ (cover_bound (scale_pos n))
  exact discard (by unfold cover; positivity) (dvd_mul_of_dvd_right hd _)

theorem support_pos (n : ℕ) : 0 < (chain n).support := by
  rw [support_eq]
  exact Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _) (by unfold cover; positivity)

/-- The fourth-root endpoint fails even after minimizing over independent levels. -/
theorem fourth_root (C : ℝ) :
    ∃ n, C * ((chain n).support : ℝ)^(1/4:ℝ) < (chain n).gap := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (24*(4*C)^4) (by norm_num : (1:ℝ) < 3)
  obtain ⟨n,hn⟩ := support_saving k
  have hs : (3:ℝ)^k * (chain n).support ≤ 24*(scale n:ℝ)^4 := by exact_mod_cast hn
  have hp : 0 < ((chain n).support : ℝ) := by exact_mod_cast support_pos n
  have pow : (4*C*((chain n).support : ℝ)^(1/4:ℝ))^4 < (scale n:ℝ)^4 := by
    rw [mul_pow, ← Real.rpow_mul_natCast hp.le]
    norm_num
    linarith only [mul_lt_mul_of_pos_right hk hp, hs]
  have lt := lt_of_pow_lt_pow_left₀ 4 (by positivity : (0:ℝ) ≤ scale n) pow
  exact ⟨n, by linarith only [lt, minimum_bound n]⟩

theorem no_uniform (ε C : ℝ) (he : ε ≤ 1/4) (hC : 0 < C) :
    ∃ n : ℕ, (chain n).sixDistinct ∧ C * ((chain n).support : ℝ)^ε < (chain n).gap := by
  obtain ⟨n,hn⟩ := fourth_root C
  have hp : 1 ≤ ((chain n).support : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (support_pos n).ne'
  exact ⟨n,distinct n,(mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hp he) hC.le).trans_lt hn⟩

theorem not_subpower :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ q : Chain, q.sixDistinct →
      q.gap ≤ C * (q.support : ℝ)^ε := by
  intro h
  obtain ⟨C,hC,H⟩ := h (1/4) (by norm_num)
  obtain ⟨n,hd,hg⟩ := no_uniform (1/4) C le_rfl hC
  exact hg.not_ge (H _ hd)

end
end Curvy.Companions.Distinct
