module

public import Curvy.ReturnClasses.Diagram

/-! # Independent levels with repeated numerical labels

The two occurrences of 1 are different positions. No relation is imposed
on the four multipliers beyond positive orientation and joint reuse.
-/

@[expose] public section
namespace Curvy.ReturnClasses.Repeated
open Companions ThreeSites
noncomputable section

variable {p : ℕ} (hp : p.Prime) (k : ℕ)

def middle (p k : ℕ) := p^(k+1)-1

include hp in
lemma middle_pos : 0 < middle p k :=
  Nat.sub_pos_of_lt (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero _))

include hp in
lemma sum : middle p k + 1 = p^(k+1) :=
  Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)

def chain (hp : p.Prime) (k : ℕ) : Chain where
  a := 1
  b := middle p k
  d := 1
  ha := Nat.one_pos
  hb := middle_pos hp k
  hd := Nat.one_pos
  ab := Nat.coprime_one_left _
  bd := Nat.coprime_one_right _
  cd := Nat.coprime_one_right _
  ae := Nat.coprime_one_left _

variable {k} {m : Profile} {x y z : ℕ}

theorem endpoint [NeZero p] (h : (chain hp k).realizes m x y z)
    (hj : joint (chain hp k) x y z ≠ 0) :
    pairing p k x z = (Nat.card (H p k) : ℝ) := by
  apply common_return h hj hp
  · change p^(k+1) ∣ 1 + middle p k
    rw [add_comm 1 (middle p k),sum hp k]
  · change p^(k+1) ∣ middle p k + 1
    rw [sum hp k]

theorem separation (hm : m.positive) (h : (chain hp k).realizes m x y z)
    (hj : joint (chain hp k) x y z ≠ 0) :
    p^k ∣ z-x ∧ p^k ≤ z-x := by
  have hu : 1*y = middle p k*x+m.u := h.1
  have hv : middle p k*z = 1*y+m.v := h.2.1
  have hxz : x < z := by
    apply Nat.lt_of_mul_lt_mul_left (a := middle p k)
    rw [hv,hu]
    have := hm.1
    omega
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have e := endpoint hp h hj
  rw [pairing_class,slot_zero,Nat.modEq_iff_dvd' hxz.le] at e
  exact ⟨e,Nat.le_of_dvd (Nat.sub_pos_of_lt hxz) e⟩

theorem support (k : ℕ) : (chain hp k).support < p^3*(p^k)^2 := by
  let b := middle p k
  have hb : 0 < b := middle_pos hp k
  have hq : b+1 = p^(k+1) := sum hp k
  have hpos := hp.pos
  have same : (b*(b+1)*(b+1)*(b+1+1)).primeFactors =
      (b*p*(b+1+1)).primeFactors := by
    simp only [Nat.primeFactors_mul (by positivity : b*(b+1)*(b+1) ≠ 0)
        (by positivity : b+1+1 ≠ 0),
      Nat.primeFactors_mul (by positivity : b*(b+1) ≠ 0) (by positivity : b+1 ≠ 0),
      Nat.primeFactors_mul hb.ne' (by positivity : b+1 ≠ 0),
      Nat.primeFactors_mul (by positivity : b*p ≠ 0) (by positivity : b+1+1 ≠ 0),
      Nat.primeFactors_mul hb.ne' hp.ne_zero]
    rw [hq,Nat.primeFactors_pow _ (Nat.succ_ne_zero _),
      Finset.union_assoc b.primeFactors p.primeFactors p.primeFactors,Finset.union_idempotent]
  change radical (1*b*1*(1+b)*(b+1)*(1+b+1)) < _
  rw [one_mul,mul_one,add_comm 1 b,radical,same]
  calc
    _ ≤ b*p*(b+1+1) := Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
    _ < p*(b+1)^2 := by nlinarith only [hp.pos]
    _ = _ := by rw [hq,pow_succ p k]; ring

theorem gap_bound (hm : m.positive) (h : (chain hp k).realizes m x y z)
    (hj : joint (chain hp k) x y z ≠ 0) :
    (chain hp k).support < p^3*(z-x)^2 :=
  (support hp k).trans_le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (separation hp hm h hj).2 2))

/-- Direct version in terms of the original companion predicate. -/
theorem dyadic (hm : m.positive) (h : (chain Nat.prime_two k).realizes m x y z)
    (hr : (chain Nat.prime_two k).reuses x y z) :
    2^k ∣ z-x ∧ 2^k ≤ z-x ∧ (chain Nat.prime_two k).support < 8*(z-x)^2 := by
  have hj := (joint_iff h).mpr hr
  have hs := separation Nat.prime_two hm h hj
  exact ⟨hs.1,hs.2,gap_bound Nat.prime_two hm h hj⟩

/-- At every exponent below one half, even the best independent levels
fail a uniform bound. Existence is part of the statement. -/
theorem no_uniform (ε C : ℝ) (hε : 0 ≤ ε) (he : ε < 1/2) (hC : 0 < C) :
    ∃ k, (∃ m : Profile, m.positive ∧ (chain hp k).feasible m) ∧
      ∀ (m : Profile) (x y z : ℕ), m.positive → (chain hp k).realizes m x y z →
        (chain hp k).reuses x y z → C * ((chain hp k).support : ℝ)^ε < ↑(z-x) := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C*((p:ℝ)^3)^ε)
    (Real.one_lt_rpow h1 (show 0 < 1-2*ε by linarith))
  obtain ⟨_,_,m,hm,_,_,hf⟩ := (chain hp n).exists_shared
  refine ⟨n,⟨m,hm,hf⟩,fun m x y z hm h hr => ?_⟩
  have hsup : ((chain hp n).support : ℝ) ≤ (p:ℝ)^3*((p:ℝ)^n)^2 := by
    exact_mod_cast (support hp n).le
  calc
    _ ≤ C * ((p:ℝ)^3*((p:ℝ)^n)^2)^ε :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsup hε) hC.le
    _ = C*((p:ℝ)^3)^ε * (((p:ℝ)^n)^2)^ε := by
      rw [Real.mul_rpow (by positivity) (by positivity),mul_assoc]
    _ < ((p:ℝ)^(1-2*ε))^n * (((p:ℝ)^n)^2)^ε := mul_lt_mul_of_pos_right hn (by positivity)
    _ = (p:ℝ)^n := by
      rw [← Real.rpow_mul_natCast h0.le,← Real.rpow_natCast_mul (by positivity),
        ← Real.rpow_natCast_mul h0.le,← Real.rpow_add h0]
      norm_num
      rw [show (1-2*ε)*n+n*(2*ε) = (n:ℝ) by ring,Real.rpow_natCast]
    _ ≤ _ := by exact_mod_cast (separation hp hm h ((joint_iff h).mpr hr)).2

end
end Curvy.ReturnClasses.Repeated
