module

public import Curvy.Jet.Balanced

/-! # The determinant class of three simultaneous integer readings

The residue of the third site is imposed on x+y. It is equivalent to
a third congruence on the determinant, with the same two input integers.
-/

@[expose] public section
noncomputable section
namespace Curvy.JetContent
open ThreeSites

variable (t : Triple) {x y m r : ℕ}

/-- Exact addition of the three global integer outputs. -/
def compatible (x y : ℕ) := shared t.a x ∧ shared t.b y ∧ shared t.c (x+y)

/-- The three signs follow from a*y = b*x + m and c = a + b. -/
def residue (m : ℕ) : Prop :=
  t.a ∣ t.b * slope t.a + m ∧ m ≡ t.a * slope t.b [MOD t.b] ∧
    m ≡ t.a * slope t.c [MOD t.c]

theorem determinant (he : t.a*y = t.b*x + m) :
    compatible t x y ↔ residue t m := by
  have ha : t.a ∣ t.b*x + m := he ▸ dvd_mul_right _ _
  have hb : m ≡ t.a*y [MOD t.b] := by
    rw [he]
    exact Nat.ModEq.modulus_mul_add.symm
  have hc : m ≡ t.a*(x+y) [MOD t.c] := by
    rw [show t.a*(x+y) = t.c*x + m by rw [← t.add, mul_add, he]; ring]
    exact Nat.ModEq.modulus_mul_add.symm
  rw [compatible, shared_iff t.ha.ne', shared_iff t.hb.ne', shared_iff t.hc.ne', residue]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · intro hx
      exact (((hx.mul_left t.b).add_right m).dvd_iff (dvd_refl _)).mp ha
    · intro hd
      exact Nat.ModEq.cancel_left_of_coprime t.cop
        (Nat.ModEq.add_right_cancel' m ((Nat.modEq_zero_iff_dvd.mpr ha).trans
          (Nat.modEq_zero_iff_dvd.mpr hd).symm))
  · exact ⟨fun h => hb.trans (h.mul_left _),
      fun h => Nat.ModEq.cancel_left_of_coprime t.cop.symm (hb.symm.trans h)⟩
  · exact ⟨fun h => hc.trans (h.mul_left _),
      fun h => Nat.ModEq.cancel_left_of_coprime t.cop_ac.symm (hc.symm.trans h)⟩

theorem spectrum (hm : 0 < m) :
    (∃ x y, 0 < x ∧ x ≤ t.a ∧ 0 < y ∧ compatible t x y ∧ t.a*y = t.b*x + m) ↔
      residue t m := by
  constructor
  · rintro ⟨x,y,_,_,_,h,e⟩
    exact (determinant t e).mp h
  · intro hr
    obtain ⟨x,y,hx,hxa,hy,e⟩ := t.represent m hm
    exact ⟨x,y,hx,hxa,hy,(determinant t e).mpr hr,e⟩

theorem one_class (hr : residue t r) :
    residue t m ↔ m ≡ r [MOD t.N] := by
  have hcop := t.cop_ac.mul_left t.cop_bc
  rw [Triple.N, ← Nat.modEq_and_modEq_iff_modEq_mul hcop,
    ← Nat.modEq_and_modEq_iff_modEq_mul t.cop]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨⟨Nat.ModEq.add_left_cancel' _ ((Nat.modEq_zero_iff_dvd.mpr a).trans
      (Nat.modEq_zero_iff_dvd.mpr hr.1).symm), b.trans hr.2.1.symm⟩, c.trans hr.2.2.symm⟩
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨((a.add_left _).dvd_iff (dvd_refl _)).mpr hr.1, b.trans hr.2.1, c.trans hr.2.2⟩

theorem nonempty_class : ∃ m, residue t m := by
  let x := t.b * slope t.a
  let u := Nat.chineseRemainder t.cop (t.a - x % t.a) (t.a * slope t.b)
  let w := Nat.chineseRemainder (t.cop_ac.mul_left t.cop_bc) u.val (t.a * slope t.c)
  obtain ⟨ha,hb⟩ := (Nat.modEq_and_modEq_iff_modEq_mul t.cop).mpr w.property.1
  refine ⟨w.val, ?_, hb.trans u.property.2, w.property.2⟩
  have he := (Nat.mod_modEq x t.a).symm.add (ha.trans u.property.1)
  rw [Nat.add_sub_of_le (Nat.mod_lt x t.ha).le] at he
  exact (he.dvd_iff (dvd_refl _)).mpr (dvd_refl _)

/-- The least positive determinant is in (0,abc], including the zero class. -/
theorem least_residue :
    ∃ r, 0 < r ∧ r ≤ t.N ∧ residue t r ∧ ∀ m, 0 < m → residue t m → r ≤ m := by
  obtain ⟨k,hk⟩ := nonempty_class t
  have e := Nat.mod_modEq k t.N
  have hl := Nat.mod_lt k t.hN
  by_cases h : k % t.N = 0
  · rw [h] at e
    refine ⟨t.N, t.hN, le_rfl, (one_class t hk).mpr
      ((Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).trans e), ?_⟩
    intro m hm hr
    exact Nat.le_of_dvd hm (Nat.modEq_zero_iff_dvd.mp (((one_class t hk).mp hr).trans e.symm))
  · refine ⟨k % t.N, Nat.pos_of_ne_zero h, hl.le, (one_class t hk).mpr e, ?_⟩
    intro m _ hr
    exact (((one_class t hk).mp hr).symm : k % t.N = m % t.N).trans_le (Nat.mod_le _ _)

theorem determinant_gcd (hr : residue t m) :
    (Nat.gcd m t.N : ℝ) = total t.N := by
  have h0 : Nat.gcd m t.a = Nat.gcd (t.b * slope t.a) t.a := by
    have e := hr.1
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd ((Nat.dvd_add_left (Nat.gcd_dvd_left m t.a)).mp
        (dvd_trans (Nat.gcd_dvd_right _ _) e)) (Nat.gcd_dvd_right _ _)
    · exact Nat.dvd_gcd ((Nat.dvd_add_right (Nat.gcd_dvd_left _ t.a)).mp
        (dvd_trans (Nat.gcd_dvd_right _ _) e)) (Nat.gcd_dvd_right _ _)
  rw [Triple.N, (t.cop_ac.mul_left t.cop_bc).gcd_mul, t.cop.gcd_mul, h0,
    hr.2.1.gcd_eq, hr.2.2.gcd_eq, Nat.gcd_comm _ t.a, Nat.gcd_comm _ t.b,
    Nat.gcd_comm _ t.c, t.cop.symm.gcd_mul_left_cancel_right, t.cop.gcd_mul_left_cancel_right,
    t.cop_ac.gcd_mul_left_cancel_right, Nat.cast_mul, Nat.cast_mul,
    total_mul (Nat.mul_pos t.ha t.hb).ne' t.hc.ne' (t.cop_ac.mul_left t.cop_bc),
    total_mul t.ha.ne' t.hb.ne' t.cop, total_gcd t.ha.ne' (slope_matches t.ha.ne'),
    total_gcd t.hb.ne' (slope_matches t.hb.ne'), total_gcd t.hc.ne' (slope_matches t.hc.ne')]

end Curvy.JetContent
end
