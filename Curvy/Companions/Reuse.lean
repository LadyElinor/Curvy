module

public import Curvy.Companions.ThreeSites

/-!
# Repeated prime factors and separation of additive directions

For a positive primitive sum a + b = c put D = rad(abc), M = abc/D.
A second positive pair (x,y) reuses the layers beyond the first if
a divides D*x, b divides D*y, and c divides D*(x+y). No primitivity
assumption is made on this second pair. The oriented determinant is
encoded by a*y = b*x + m so all of the arithmetic stays in the naturals.
-/

@[expose] public section
namespace Curvy.ThreeSites.Triple

noncomputable section

variable (t : Triple)

def D := radical t.N
def M := t.N / t.D

lemma D_dvd : t.D ∣ t.N := Nat.prod_primeFactors_dvd _
lemma D_pos : 0 < t.D := Nat.pos_of_dvd_of_pos t.D_dvd t.hN
lemma factor : t.D * t.M = t.N := Nat.mul_div_cancel' t.D_dvd
lemma M_pos : 0 < t.M := by
  by_contra! h
  have h0 := t.factor
  rw [show t.M = 0 by omega, mul_zero] at h0
  exact t.hN.ne h0

/-- Retain all repeated prime factors with their original labels. -/
def reuses (x y : ℕ) : Prop :=
  t.a ∣ t.D*x ∧ t.b ∣ t.D*y ∧ t.c ∣ t.D*(x+y)

lemma cop_ac : Nat.Coprime t.a t.c := by
  rw [← t.add, Nat.coprime_self_add_right]
  exact t.cop

lemma cop_bc : Nat.Coprime t.b t.c := by
  rw [← t.add, Nat.coprime_add_self_right]
  exact t.cop.symm

/-- The c congruence depends on addition. The other two use coprimality. -/
theorem determinant_iff {x y m : ℕ} (h : t.a*y = t.b*x + m) :
    t.reuses x y ↔ t.M ∣ m := by
  have e : t.a*(t.D*y) = t.b*(t.D*x) + t.D*m := by
    calc
      _ = t.D*(t.a*y) := by ring
      _ = _ := by rw [h]; ring
  have f : t.a*(t.D*(x+y)) = t.c*(t.D*x) + t.D*m := by
    rw [← t.add, mul_add t.D, mul_add t.a, e]
    ring
  have ha : t.a ∣ t.D*x ↔ t.a ∣ t.D*m := by
    have hd : t.a ∣ t.b*(t.D*x) + t.D*m := e ▸ dvd_mul_right _ _
    constructor
    · intro h'
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h' _)).mp hd
    · intro h'
      exact t.cop.dvd_of_dvd_mul_left ((Nat.dvd_add_left h').mp hd)
  have hb : t.b ∣ t.D*y ↔ t.b ∣ t.D*m := by
    have hh : t.b ∣ t.a*(t.D*y) ↔ t.b ∣ t.D*m := by
      rw [e, Nat.dvd_add_right (dvd_mul_right _ _)]
    exact ⟨fun h' => hh.mp (dvd_mul_of_dvd_right h' _),
      fun h' => t.cop.symm.dvd_of_dvd_mul_left (hh.mpr h')⟩
  have hc : t.c ∣ t.D*(x+y) ↔ t.c ∣ t.D*m := by
    have hh : t.c ∣ t.a*(t.D*(x+y)) ↔ t.c ∣ t.D*m := by
      rw [f, Nat.dvd_add_right (dvd_mul_right _ _)]
    exact ⟨fun h' => hh.mp (dvd_mul_of_dvd_right h' _),
      fun h' => t.cop_ac.symm.dvd_of_dvd_mul_left (hh.mpr h')⟩
  rw [reuses, ha, hb, hc, ← Nat.mul_dvd_mul_iff_left t.D_pos (b := t.M), t.factor]
  constructor
  · rintro ⟨u,v,w⟩
    exact (t.cop_ac.mul_left t.cop_bc).mul_dvd_of_dvd_of_dvd
      (t.cop.mul_dvd_of_dvd_of_dvd u v) w
  · intro h'
    exact ⟨dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h',
      dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) h',
      dvd_trans (dvd_mul_left _ _) h'⟩

/-- Every positive determinant has a positive representative with x ≤ a.
The CRT solution w satisfies w = b*q, w ≡ m mod a, 0 ≤ q < a.
Taking x = a - q makes b*x + m divisible by a. -/
theorem represent (m : ℕ) (hm : 0 < m) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ t.a ∧ 0 < y ∧ t.a*y = t.b*x + m := by
  let w := Nat.chineseRemainder t.cop m 0
  have lo : w.val < t.a*t.b := Nat.chineseRemainder_lt_mul t.cop m 0 t.ha.ne' t.hb.ne'
  obtain ⟨q,hq⟩ := Nat.modEq_zero_iff_dvd.mp w.property.2
  have hqa : q < t.a := by
    rw [hq, mul_comm t.a] at lo
    exact (Nat.mul_lt_mul_left t.hb).mp lo
  let x := t.a-q
  have hx : 0 < x := Nat.sub_pos_of_lt hqa
  have hu : w.val + t.b*x = t.a*t.b := by
    rw [hq, ← mul_add, show q+x = t.a from Nat.add_sub_of_le hqa.le, mul_comm]
  have hd : t.a ∣ t.b*x + m := by
    rw [add_comm, ← ((w.property.1.add_right (t.b*x)).dvd_iff (dvd_refl t.a)), hu]
    exact dvd_mul_right _ _
  obtain ⟨y,hy⟩ := hd
  refine ⟨x,y,hx,Nat.sub_le _ _,?_,hy.symm⟩
  by_contra! hn
  rw [show y = 0 by omega, mul_zero] at hy
  omega

/-- Every positive multiple occurs, including the first. -/
theorem spectrum (m : ℕ) (hm : 0 < m) :
    (∃ x y : ℕ, 0 < x ∧ x ≤ t.a ∧ 0 < y ∧ t.reuses x y ∧ t.a*y = t.b*x + m)
      ↔ t.M ∣ m := by
  constructor
  · rintro ⟨x,y,_,_,_,h,e⟩
    exact (t.determinant_iff e).mp h
  · intro hd
    obtain ⟨x,y,hx,hxa,hy,e⟩ := t.represent m hm
    exact ⟨x,y,hx,hxa,hy,(t.determinant_iff e).mpr hd,e⟩


/-- Positive oriented competitors. The original direction has zero determinant. -/
def transversal (x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ t.reuses x y ∧ t.b*x < t.a*y

def gap (x y : ℕ) : ℝ := (y : ℝ)/t.b - (x : ℝ)/t.a

def step : ℝ := (t.c : ℝ) / t.D

theorem gap_formula {x y m : ℕ} (h : t.a*y = t.b*x + m) :
    t.gap x y = (m : ℝ) / ((t.a : ℝ)*t.b) := by
  have e : (t.a : ℝ)*y = (t.b : ℝ)*x + m := by exact_mod_cast h
  rw [gap, div_sub_div _ _ (Nat.cast_ne_zero.mpr t.hb.ne') (Nat.cast_ne_zero.mpr t.ha.ne'),
    mul_comm (y:ℝ), e, add_sub_cancel_left, mul_comm (t.b:ℝ)]

theorem step_eq : t.step = (t.M : ℝ) / ((t.a : ℝ)*t.b) := by
  have hd : (0:ℝ) < t.D := by exact_mod_cast t.D_pos
  have hab : (0:ℝ) < (t.a:ℝ)*t.b := by exact_mod_cast Nat.mul_pos t.ha t.hb
  rw [step, div_eq_div_iff hd.ne' hab.ne', mul_comm (t.c:ℝ), mul_comm (t.M:ℝ)]
  exact_mod_cast t.factor.symm

theorem unavoidable {x y : ℕ} (h : t.transversal x y) : t.step ≤ t.gap x y := by
  obtain ⟨_,_,hr,hl⟩ := h
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hl.le
  have hm : 0 < m := by omega
  have hd := Nat.le_of_dvd hm ((t.determinant_iff e).mp hr)
  rw [t.step_eq, t.gap_formula e]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hd) (by positivity)

theorem attained : ∃ x y : ℕ, t.transversal x y ∧ x ≤ t.a ∧ t.gap x y = t.step := by
  obtain ⟨x,y,hx,hle,hy,hr,e⟩ := (t.spectrum _ t.M_pos).mpr (dvd_refl _)
  have hm := t.M_pos
  refine ⟨x,y,⟨hx,hy,hr,?_⟩,hle,?_⟩
  · omega
  · rw [t.step_eq, t.gap_formula e]

/-- The least positive relative gap equals c/rad(abc). -/
theorem least_gap :
    IsLeast {g : ℝ | ∃ x y : ℕ, t.transversal x y ∧ t.gap x y = g} t.step := by
  obtain ⟨x,y,h,_,e⟩ := t.attained
  refine ⟨⟨x,y,h,e⟩,?_⟩
  rintro _ ⟨s,u,h',rfl⟩
  exact t.unavoidable h'

theorem log_step : Real.log t.step = t.H - t.first := by
  rw [step, Real.log_div (Nat.cast_ne_zero.mpr t.hc.ne') (Nat.cast_ne_zero.mpr t.D_pos.ne'),
    t.first_eq, support_log]
  rfl

/-- Logarithmic cost of the exact lattice step before normalizing coordinates. -/
theorem log_repeats : L t.M = t.full - t.first := by
  rw [t.full_eq, t.first_eq, support_log, eq_sub_iff_add_eq]
  change Real.log t.M + Real.log t.D = Real.log t.N
  rw [← Real.log_mul (Nat.cast_ne_zero.mpr t.M_pos.ne') (Nat.cast_ne_zero.mpr t.D_pos.ne'),
    mul_comm, ← Nat.cast_mul, t.factor]

/-- The question of controlling the cost is a question about a second direction.
Use the original a-width and allow the b-height to expand by C * D^ε. -/
def hasCompanion (B : ℝ) : Prop :=
  ∃ x y : ℕ, t.transversal x y ∧ x ≤ t.a ∧ (y:ℝ)/t.b ≤ B

theorem companion_upper : t.hasCompanion (1+t.step) := by
  obtain ⟨x,y,h,hle,he⟩ := t.attained
  have hx : (x:ℝ) / t.a ≤ 1 :=
    (div_le_one (by exact_mod_cast t.ha : (0:ℝ) < t.a)).mpr (by exact_mod_cast hle)
  unfold gap at he
  exact ⟨x,y,h,hle,by linarith⟩

theorem companion_lower {B : ℝ} (h : t.hasCompanion B) : t.step < B := by
  obtain ⟨x,y,hxy,_,hy⟩ := h
  have hx : 0 < (x:ℝ) / t.a := div_pos (by exact_mod_cast hxy.1) (by exact_mod_cast t.ha)
  have hg := t.unavoidable hxy
  unfold gap at hg
  linarith

theorem scale_iff (ε C : ℝ) :
    (t.c:ℝ) ≤ C * (t.D:ℝ) ^ (1+ε) ↔ t.step ≤ C * (t.D:ℝ) ^ ε := by
  have hd : (0:ℝ) < t.D := by exact_mod_cast t.D_pos
  rw [Real.rpow_add hd, Real.rpow_one, step, div_le_iff₀ hd, mul_assoc, mul_comm _ (t.D:ℝ)]

/-- The companion existence principle is equivalent to abc at the same exponent.
The reverse construction increases the multiplier by at most one. -/
theorem companion_iff (ε : ℝ) (hε : 0 ≤ ε) :
    (∃ C : ℝ, 0 < C ∧ ∀ u : Triple, (u.c:ℝ) ≤ C * (u.D:ℝ) ^ (1+ε)) ↔
    (∃ B : ℝ, 0 < B ∧ ∀ u : Triple, u.hasCompanion (B * (u.D:ℝ) ^ ε)) := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C+1,by positivity,fun u => ?_⟩
    have he := (u.scale_iff ε C).mp (h u)
    have h1 : 1 ≤ (u.D:ℝ) ^ ε :=
      Real.one_le_rpow (by exact_mod_cast u.D_pos : 1 ≤ (u.D:ℝ)) hε
    obtain ⟨x,y,ht,hx,hy⟩ := u.companion_upper
    exact ⟨x,y,ht,hx,by linarith⟩
  · rintro ⟨B,hB,h⟩
    exact ⟨B,hB,fun u => (u.scale_iff ε B).mpr (u.companion_lower (h u)).le⟩

/-- Every prime in the original support contributes all layers after its first. -/
theorem repeats_product : t.M = ∏ p ∈ t.N.primeFactors, p ^ (t.N.factorization p - 1) := by
  apply Nat.mul_left_cancel t.D_pos
  rw [t.factor]
  calc
    t.N = ∏ p ∈ t.N.primeFactors, p ^ t.N.factorization p :=
      Nat.prod_primeFactors_pow_factorization t.hN.ne'
    _ = _ := by
      rw [D, radical, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hv := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd t.hN.ne'
        (Nat.dvd_of_mem_primeFactors hp)
      rw [← pow_succ', Nat.sub_add_cancel hv]

/-- Each determinant has only one representative in the positive strip 0 < x ≤ a. -/
theorem strip_unique {x y u v m : ℕ} (hx : 0 < x) (hx' : x ≤ t.a)
    (hu : 0 < u) (hu' : u ≤ t.a)
    (e : t.a*y = t.b*x + m) (f : t.a*v = t.b*u + m) :
    x = u ∧ y = v := by
  have h : t.b*x + m ≡ t.b*u + m [MOD t.a] := by
    rw [← e, ← f]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have h1 : x ≡ u [MOD t.a] :=
    Nat.ModEq.cancel_left_of_coprime t.cop.gcd_eq_one
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl m) h)
  have h2 : x - 1 ≡ u - 1 [MOD t.a] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
    rwa [Nat.sub_add_cancel hx, Nat.sub_add_cancel hu]
  have h3 := h2.eq_of_lt_of_lt (by omega) (by omega)
  have xe : x = u := by omega
  rw [xe] at e
  exact ⟨xe, Nat.mul_left_cancel t.ha (e.trans f.symm)⟩

/-- At or above the unit threshold there is no second positive oriented
direction in the original a by b rectangle. -/
theorem no_room (h : t.D ≤ t.c) : ¬ t.hasCompanion 1 := by
  intro he
  have hd : (0:ℝ) < t.D := by exact_mod_cast t.D_pos
  have hs : 1 ≤ t.step := (one_le_div hd).mpr (by exact_mod_cast h)
  exact hs.not_gt (t.companion_lower he)

end
end Curvy.ThreeSites.Triple

namespace Curvy.ThreeSites

/-- For a near-sum the shortfall e remains visible after taking congruences.
This statement uses no coprimality and d can be any positive or zero scale. -/
theorem defect_test {a b c e d x y m : ℕ}
    (he : a+b+e = c) (h : a*y = b*x+m) (hxy : c ∣ d*(x+y)) :
    c ∣ d*m ↔ c ∣ d*e*x := by
  have eq : a*(d*(x+y)) + d*e*x = c*(d*x) + d*m := by
    calc
      _ = d*(a*y) + d*(a*x) + d*e*x := by ring
      _ = _ := by rw [h, ← he]; ring
  have hd : c ∣ a*(d*(x+y)) := dvd_mul_of_dvd_right hxy _
  rw [← Nat.dvd_add_right (dvd_mul_right c (d*x)), ← eq, Nat.dvd_add_right hd]

/-- The same support as (1,24,25), but the sum is short by 6.
The positive test pair (1,24) reuses the layers of (1,18,25).
Its determinant 6 is not divisible by the predicted step 15. -/
theorem defect_example :
    1 ∣ 30*1 ∧ 18 ∣ 30*24 ∧ 25 ∣ 30*(1+24) ∧
    1*24 = 18*1 + 6 ∧ ¬ (15 ∣ 6) := by decide

end Curvy.ThreeSites
