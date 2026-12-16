module

public import Curvy.Companions.Completion

/-! # A cost of coupling the two inner levels

Take (a,b,d) = (1, 2·4^n - 1, 3). All six labels are distinct for n ≥ 1.
Even before imposing the outer reuse conditions, a common inner multiplier
forces a first relative gap at least sqrt(b/720).
-/

@[expose] public section
namespace Curvy.Companions
open ThreeSites
noncomputable section

lemma dyadic_layer (n : ℕ) : layer (2*4^n) = 4^n := by
  have h : radical (2*4^n) = 2 := by
    unfold radical
    rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_succ',
      Nat.primeFactors_pow _ (Nat.succ_ne_zero _),Nat.prime_two.primeFactors]
    simp
  rw [layer,h,Nat.mul_div_cancel_left _ (by decide)]

lemma unit_layer : layer 1 = 1 := by simp [layer,radical]
lemma three_layer : layer 3 = 1 := by
  rw [layer,radical,Nat.prime_three.primeFactors,Finset.prod_singleton]

namespace Cost

def middle (n : ℕ) := 2*4^n-1

lemma middle_eq (n : ℕ) : middle n + 1 = 2 * 4^n :=
  Nat.sub_add_cancel (show 0 < 2 * (4:ℕ)^n by positivity)

lemma middle_pos (n : ℕ) : 0 < middle n := by
  have := middle_eq n
  have : 0 < (4:ℕ)^n := by positivity
  omega

lemma mod_three (n : ℕ) : middle n % 3 = 1 := by
  have h : (4:ℕ)^n % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have := middle_eq n
  omega

def separated (n : ℕ) : Chain where
  a := 1
  b := middle n
  d := 3
  ha := by decide
  hb := middle_pos n
  hd := by decide
  ab := Nat.coprime_one_left _
  bd := (Nat.prime_three.coprime_iff_not_dvd.mpr (by have := mod_three n; omega)).symm
  cd := (Nat.prime_three.coprime_iff_not_dvd.mpr (by have := mod_three n; omega)).symm
  ae := Nat.coprime_one_left _

theorem distinct {n : ℕ} (hn : 0 < n) :
    1 < (separated n).d ∧ (separated n).d < middle n ∧
    middle n < 1 + middle n ∧ 1 + middle n < middle n + 3 ∧
    middle n + 3 < 1 + middle n + 3 := by
  have := Nat.le_self_pow hn.ne' 4
  have := middle_eq n
  change 1 < 3 ∧ 3 < middle n ∧ _
  omega

lemma first (n : ℕ) : (separated n).minima.u = layer (middle n) * 4^n := by
  rw [Chain.minima, layers (separated n).abSum]
  change layer 1 * layer (middle n) * layer (1+middle n) = _
  rw [unit_layer,one_mul,add_comm 1,middle_eq,dyadic_layer]

lemma second (n : ℕ) :
    (separated n).minima.v = layer (middle n) * layer (middle n + 3) := by
  rw [Chain.minima, layers (separated n).bdSum]
  change layer (middle n) * layer 3 * layer (middle n + 3) = _
  rw [three_layer,mul_one]

/-- Two positive multiples of b. Multiplication by the radical exchanges
the two complementary factors of b+3. -/
private lemma constraints {b Q E S r s : ℕ} (hQ : b+1 = 2*Q) (hE : S*E = b+3)
    (hd : b ∣ 3*(r*Q) + (1+b)*(s*E)) :
    b ∣ 3*r+2*s*E ∧ b ∣ 3*r*S+6*s := by
  have one : b ∣ 3*r + 2*s*E := by
    have he : 2*(3*(r*Q)+(1+b)*(s*E)) = b*(3*r+2*s*E) + (3*r+2*s*E) := by
      linarith only [congrArg (fun n => 3*r*n) hQ]
    rw [← Nat.dvd_add_right (dvd_mul_right b (3*r+2*s*E)),← he]
    exact dvd_mul_of_dvd_right hd _
  refine ⟨one,?_⟩
  have he : S*(3*r+2*s*E) = b*(2*s) + (3*r*S+6*s) := by
    linarith only [congrArg (fun n => 2*s*n) hE]
  rw [← Nat.dvd_add_right (dvd_mul_right b (2*s)),← he]
  exact dvd_mul_of_dvd_right one _

private lemma size {b E S r s H : ℕ} (hb : 0 < b) (hE : S*E = b+3)
    (hr : 0 < r) (hs : 0 < s) (rH : r ≤ H) (sH : s ≤ H)
    (hd : b ∣ 3*r+2*s*E ∧ b ∣ 3*r*S+6*s) : b ≤ 180*H^2 := by
  have ep : 0 < E := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at hE; omega
  have sp : 0 < S := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at hE; omega
  have l : b ≤ 5*H*E := by
    have h := Nat.le_of_dvd (by positivity) hd.1
    linarith only [h, Nat.mul_le_mul_right E sH, rH, Nat.mul_le_mul_left H ep]
  have r' : b ≤ 9*H*S := by
    have h := Nat.le_of_dvd (by positivity) hd.2
    linarith only [h, Nat.mul_le_mul_right S rH, sH, Nat.mul_le_mul_left H sp]
  apply (Nat.mul_le_mul_left_iff hb).mp
  calc
    b*b ≤ 5*H*E*(9*H*S) := Nat.mul_le_mul l r'
    _ = S*E*(45*H^2) := by ring
    _ ≤ 4*b*(45*H^2) := Nat.mul_le_mul_right _ (by omega)
    _ = b*(180*H^2) := by ring

/-- Works even for unequal inner multipliers. With k = l the right-hand
side is 720 times the square of the actual first determinant. -/
theorem lower {n k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hd : middle n ∣ (separated n).leftNum
      (k*(separated n).minima.u) (l*(separated n).minima.v)) :
    middle n ^ 3 ≤ 720 * (max k l * (separated n).minima.u)^2 := by
  let b := middle n
  let H := max k l * layer b
  have hb := middle_pos n
  have hp := layer_pos hb
  rw [Chain.leftNum,first,second,← mul_assoc k,← mul_assoc l] at hd
  have h : b ≤ 180*H^2 := size hb (layer_factor (b+3)) (Nat.mul_pos hk hp)
    (Nat.mul_pos hl hp) (Nat.mul_le_mul_right _ (le_max_left _ _))
    (Nat.mul_le_mul_right _ (le_max_right _ _))
    (constraints (middle_eq n) (layer_factor (b+3)) hd)
  rw [first,← mul_assoc]
  change b^3 ≤ 720*(H*4^n)^2
  calc
    b^3 = b*b^2 := by ring
    _ ≤ 180*H^2 * (2*4^n)^2 :=
      Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.le.intro (middle_eq n)) _)
    _ = _ := by ring

theorem shared_lower {n k : ℕ} (hk : 0 < k)
    (h : (separated n).joins (k*(separated n).minima.u) (k*(separated n).minima.v)) :
    middle n ^ 3 ≤ 720 * (k*(separated n).minima.u)^2 := by
  have hp := (separated n).minima_pos
  have hd := (Chain.joins_iff (Nat.mul_pos hk hp.1) (Nat.mul_pos hk hp.2.1)).mp h
  simpa only [max_self] using lower (n := n) hk hk (dvd_trans (dvd_mul_right _ _) hd.2.2.1)

end Cost

/-- Each prime appearing anywhere in the six labels counts once. -/
def Chain.support (q : Chain) := radical
  (q.a*q.b*q.d*(q.a+q.b)*(q.b+q.d)*(q.a+q.b+q.d))

namespace Cost

theorem support_upper (n : ℕ) : (separated n).support ≤ 120 * middle n ^ 3 := by
  let b := middle n
  have hb : 0 < b := middle_pos n
  have hc : (1+b).primeFactors = Nat.primeFactors 2 := by
    rw [add_comm, middle_eq, show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_succ',
      Nat.primeFactors_pow _ (Nat.succ_ne_zero _)]
  have hp : (1*b*3*(1+b)*(b+3)*(1+b+3)).primeFactors =
      (1*b*3*2*(b+3)*(1+b+3)).primeFactors := by
    have mul {u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
        (eq : u.primeFactors = v.primeFactors) : (u*w).primeFactors = (v*w).primeFactors := by
      rw [Nat.primeFactors_mul hu.ne' hw.ne',Nat.primeFactors_mul hv.ne' hw.ne',eq]
    apply mul (by positivity) (by positivity) (by positivity)
    apply mul (by positivity) (by positivity) (by positivity)
    rw [mul_comm (1*b*3) (1+b),mul_comm (1*b*3) 2]
    exact mul (by positivity) (by positivity) (by positivity) hc
  change radical (1*b*3*(1+b)*(b+3)*(1+b+3)) ≤ 120*b^3
  unfold radical
  rw [hp]
  calc
    _ ≤ 1*b*3*2*(b+3)*(1+b+3) := Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
    _ ≤ 1*b*3*2*(4*b)*(5*b) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = 120*b^3 := by ring

/-- If the second level is at most L times the first, there is still
a square-root lower bound on the first gap, with constant depending on L. -/
theorem gap_lower {n k l L : ℕ} (hk : 0 < k) (hl : 0 < l) (hL : 1 ≤ L)
    (hr : l ≤ L*k)
    (h : (separated n).joins (k*(separated n).minima.u) (l*(separated n).minima.v)) :
    (middle n:ℝ) ≤ 720 * ((L:ℝ) * (k * (separated n).abSum.step))^2 := by
  have hp := (separated n).minima_pos
  have hd := (Chain.joins_iff (Nat.mul_pos hk hp.1) (Nat.mul_pos hl hp.2.1)).mp h
  have hmax : max k l ≤ L*k := max_le (by simpa using Nat.mul_le_mul_right k hL) hr
  have hnat := (lower (n := n) hk hl (dvd_trans (dvd_mul_right _ _) hd.2.2.1)).trans
    (Nat.mul_le_mul_left 720 (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hmax) _))
  have hreal : (middle n:ℝ)^3 ≤ 720 * ((L:ℝ)*k*(separated n).abSum.M)^2 := by
    exact_mod_cast hnat
  have hb : (0:ℝ) < middle n := by exact_mod_cast middle_pos n
  rw [(separated n).abSum.step_eq]
  change _ ≤ 720 * ((L:ℝ) * (k * ((separated n).abSum.M / ((↑(1:ℕ):ℝ) * middle n))))^2
  rw [Nat.cast_one,one_mul,← mul_div_assoc,← mul_div_assoc,div_pow,← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  linarith only [hreal]

/-- A fixed power 1/12 already fails, even with support from every label.
There is always an assignment at equal levels by Chain.exists_shared. -/
theorem no_subpower (C : ℝ) (hC : 0 < C) (L : ℕ) (hL : 1 ≤ L) :
    ∃ n : ℕ, 0 < n ∧ ∀ k l : ℕ, 0 < k → 0 < l → l ≤ L*k →
      (separated n).joins (k*(separated n).minima.u) (l*(separated n).minima.v) →
      C * ((separated n).support:ℝ)^(1/12:ℝ) < k * (separated n).abSum.step := by
  let A : ℝ := 720^6 * ((L:ℝ)*C)^12
  obtain ⟨n,hn⟩ := exists_nat_gt (120*A)
  have ha : 0 < A := by unfold A; positivity
  have hn' : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith only [ha,hn])
  refine ⟨n,hn',fun k l hk hl hr hj => ?_⟩
  let b : ℝ := middle n
  let S : ℝ := (separated n).support
  have hs : 0 ≤ S := by unfold S; positivity
  have hb : 0 < b := by unfold b; exact_mod_cast middle_pos n
  have hn3 : 120*A < b^3 := by
    have hnb : n ≤ middle n := by
      have := Nat.lt_pow_self (n := n) (by decide : 1 < (4:ℕ))
      have := middle_eq n
      omega
    exact hn.trans_le (by unfold b; exact_mod_cast hnb.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _))
  have hs' : S ≤ 120 * b^3 := by unfold b S; exact_mod_cast support_upper n
  by_contra! he
  have h := gap_lower hk hl hL hr hj
  have he' : (L:ℝ)*(k*(separated n).abSum.step) ≤ L*(C*S^(1/12:ℝ)) :=
    mul_le_mul_of_nonneg_left he (by positivity)
  have hp : (0:ℝ) ≤ L*(k*(separated n).abSum.step) := by
    unfold ThreeSites.Triple.step; positivity
  have hb' : b ≤ 720 * ((L:ℝ)*(C*S^(1/12:ℝ)))^2 :=
    h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp he' 2) (by norm_num))
  have idS : (S^(1/12:ℝ))^12 = S := by
    rw [← Real.rpow_mul_natCast hs]; norm_num
  have bad : b^6 < b^6 := by
    calc
      _ ≤ (720 * ((L:ℝ)*(C*S^(1/12:ℝ)))^2)^6 := pow_le_pow_left₀ hb.le hb' _
      _ = A * (S^(1/12:ℝ))^12 := by unfold A; ring
      _ = A * S := by rw [idS]
      _ ≤ A * (120*b^3) := mul_le_mul_of_nonneg_left hs' ha.le
      _ = 120*A*b^3 := by ring
      _ < b^3*b^3 := mul_lt_mul_of_pos_right hn3 (by positivity)
      _ = b^6 := by ring
  exact (lt_irrefl _) bad

end Cost
end
end Curvy.Companions
