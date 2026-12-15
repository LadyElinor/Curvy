module

public import Curvy.ReturnClasses.Shared

/-! # The shared-coordinate obstruction at unit endpoints

A Chinese remainder calculation identifies the cokernel, including
its group law. It also gives the endpoint test on the extracted trace.
-/

@[expose] public section
namespace Curvy.ReturnClasses.Shared
open Companions
noncomputable section

variable (m n a d : ℕ)

def comparison : Cells m n →+ ZMod (m.gcd n) where
  toFun v := d * ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (m.gcd n)) v.1 -
    a * ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (m.gcd n)) v.2
  map_zero' := by simp
  map_add' := by
    intro v w
    simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add]
    abel

theorem compare_nat (u v : ℕ) :
    comparison m n a d (u, v) = ↑(d*u) - ↑(a*v) := by
  simp only [comparison, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_natCast, Nat.cast_mul]

variable {m n a d}

theorem injective [NeZero m] [NeZero n] (ha : a.Coprime m) (hd : d.Coprime n) :
    Function.Injective (differential m n a d) := by
  let _ : NeZero (m.lcm n) := ⟨(Nat.lcm_pos (NeZero.pos m) (NeZero.pos n)).ne'⟩
  intro u v he
  have eq (r s : ℕ) (hr : r.Coprime s) (h : (↑(r*u.val) : ZMod s) = ↑(r*v.val)) :
      u.val ≡ v.val [MOD s] :=
    Nat.ModEq.cancel_left_of_coprime hr.symm ((ZMod.natCast_eq_natCast_iff ..).mp h)
  have h : differential m n a d u.val = differential m n a d v.val := by
    simpa only [ZMod.natCast_zmod_val] using he
  rw [restriction, restriction, Prod.mk.injEq] at h
  have ht := (ZMod.natCast_eq_natCast_iff ..).mpr
    (Nat.mod_lcm (eq a m ha h.1) (eq d n hd h.2))
  simpa only [ZMod.natCast_zmod_val] using ht

private theorem preimage [NeZero m] (ha : a.Coprime m) (u : ZMod m) :
    ∃ r : ℕ, (↑(a*r) : ZMod m) = u := by
  refine ⟨((a:ZMod m)⁻¹*u).val, ?_⟩
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc, ZMod.coe_mul_inv_eq_one _ ha, one_mul]

theorem range_eq_ker [NeZero m] [NeZero n] (ha : a.Coprime m) (hd : d.Coprime n) :
    (differential m n a d).range = (comparison m n a d).ker := by
  let _ : NeZero (m.lcm n) := ⟨(Nat.lcm_pos (NeZero.pos m) (NeZero.pos n)).ne'⟩
  ext w
  change (∃ y, differential m n a d y = w) ↔ comparison m n a d w = 0
  constructor
  · rintro ⟨y,rfl⟩
    rw [← ZMod.natCast_zmod_val y, restriction, compare_nat]
    push_cast
    ring
  · obtain ⟨r,hr⟩ := preimage ha w.1
    obtain ⟨s,hs⟩ := preimage hd w.2
    have hw : w = (↑(a*r), ↑(d*s)) := Prod.ext hr.symm hs.symm
    rw [hw, compare_nat, sub_eq_zero, ZMod.natCast_eq_natCast_iff,
      ← mul_assoc, ← mul_assoc, mul_comm d a]
    intro h
    have hm := (ha.of_dvd_right (Nat.gcd_dvd_left m n)).mul_left
      (hd.of_dvd_right (Nat.gcd_dvd_right m n))
    obtain ⟨y,hy,hz⟩ := Nat.chineseRemainder' (Nat.ModEq.cancel_left_of_coprime hm.symm h)
    refine ⟨y, ?_⟩
    rw [restriction, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
    exact ⟨hy.mul_left a, hz.mul_left d⟩

theorem onto [NeZero m] (hd : d.Coprime n) :
    Function.Surjective (comparison m n a d) := by
  let _ : NeZero (m.gcd n) := ⟨(Nat.gcd_pos_of_pos_left n (NeZero.pos m)).ne'⟩
  intro w
  obtain ⟨u,hu⟩ := preimage (hd.of_dvd_right (Nat.gcd_dvd_right m n)) w
  refine ⟨(↑u, ↑(0:ℕ)), ?_⟩
  rw [compare_nat, mul_zero, Nat.cast_zero, sub_zero, hu]

def quotient [NeZero m] [NeZero n] (ha : a.Coprime m) (hd : d.Coprime n) :
    H₁ m n a d ≃+ ZMod (m.gcd n) :=
  (QuotientAddGroup.quotientAddEquivOfEq (range_eq_ker ha hd)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (onto hd))

theorem obstruction_iff [NeZero m] [NeZero n] (ha : a.Coprime m) (hd : d.Coprime n)
    (b x z : ℕ) : obstruction m n a b d x z = 0 ↔
      d*(b*x) ≡ a*(b*z) [MOD m.gcd n] := by
  change (↑(ends m n b x z) : H₁ m n a d) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff, range_eq_ker ha hd, AddMonoidHom.mem_ker, ends,
    compare_nat, sub_eq_zero, ZMod.natCast_eq_natCast_iff]

/-- With unit endpoints there is at most one lift per common period. -/
theorem trace_crt (q : Chain) {k l : ℕ} (hk : level q.abSum k) (hl : level q.bdSum l)
    (ha : q.a.Coprime q.abSum.M) (hd : q.d.Coprime q.bdSum.M) (x z : ℕ) :
    trace q k l x z =
      if q.d*(q.b*x) ≡ q.a*(q.b*z) [MOD q.abSum.M.gcd q.bdSum.M] then
        (q.abSum.M : ℝ) * q.bdSum.M else 0 := by
  classical
  let _ : NeZero q.abSum.M := ⟨q.abSum.M_pos.ne'⟩
  let _ : NeZero q.bdSum.M := ⟨q.bdSum.M_pos.ne'⟩
  have hcard : Nat.card (δ q).ker = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨0,fun u => Subtype.ext ?_⟩
    apply injective ha hd
    exact u.property.trans (map_zero (δ q)).symm
  rw [trace_eq q hk hl, hcard, Nat.cast_one, one_mul]
  exact if_congr (obstruction_iff ha hd q.b x z) rfl rfl

end
end Curvy.ReturnClasses.Shared
