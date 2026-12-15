module

public import Curvy.ReturnClasses.MarkedDiagram
public import Curvy.Companions.MinimumGap

/-! # Eliminating the middle label in all four congruences

For fixed endpoints the four differences are the components of one
class modulo the image of a cyclic group. Its order of summation is the
lcm of the four residual moduli. A shorter period controls the kernel.
-/

@[expose] public section
namespace Curvy.ReturnClasses.Four
open Companions Marked
noncomputable section

variable (q : Chain)

abbrev period := (q.minima.u.lcm q.minima.v).lcm (q.minima.w.lcm q.minima.t)

theorem period_pos : 0 < period q :=
  Nat.lcm_pos (Nat.lcm_pos q.minima_pos.1 q.minima_pos.2.1)
    (Nat.lcm_pos q.minima_pos.2.2.1 q.minima_pos.2.2.2)

instance : NeZero (period q) := ⟨(period_pos q).ne'⟩
abbrev Label := ZMod (period q)
abbrev Cells := Shared.Cells q.minima.u q.minima.v × Shared.Cells q.minima.w q.minima.t

/-- The second pair swaps the endpoint coefficients. Both depend on the
same residue, reduced to the respective two-face periods. -/
def δ : Label q →+ Cells q :=
  ((Shared.differential q.minima.u q.minima.v q.a q.d).comp
    (ZMod.castHom (Nat.dvd_lcm_left _ _) _).toAddMonoidHom).prod
  ((Shared.differential q.minima.w q.minima.t q.d q.a).comp
    (ZMod.castHom (Nat.dvd_lcm_right _ _) _).toAddMonoidHom)

def target (x z : ℕ) : Cells q :=
  (Shared.ends q.minima.u q.minima.v q.b x z,
    (↑((q.a+q.b)*z) - ↑(q.d*x), ↑((q.b+q.d)*x) - ↑(q.a*z)))

theorem restriction (y : ℕ) : δ q y =
    ((↑(q.a*y), ↑(q.d*y)), (↑(q.d*y), ↑(q.a*y))) := by
  change (Shared.differential q.minima.u q.minima.v q.a q.d
    (ZMod.castHom (Nat.dvd_lcm_left _ _) _ (y : Label q)),
    Shared.differential q.minima.w q.minima.t q.d q.a
    (ZMod.castHom (Nat.dvd_lcm_right _ _) _ (y : Label q))) = _
  rw [map_natCast, Shared.restriction, map_natCast, Shared.restriction]

abbrev H₁ := Cells q ⧸ (δ q).range
def defect (x z : ℕ) : H₁ q :=
  QuotientAddGroup.mk' (δ q).range (target q x z)

theorem representative (x z : ℕ) (y : Label q) :
    QuotientAddGroup.mk' (δ q).range (target q x z - δ q y) = defect q x z := by
  have hz : QuotientAddGroup.mk' (δ q).range (δ q y) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨y,rfl⟩
  rw [map_sub,hz,sub_zero,defect]

theorem lift (x z : ℕ) :
    defect q x z = 0 ↔ ∃ y, δ q y = target q x z :=
  QuotientAddGroup.eq_zero_iff _

theorem compatible (x y z : ℕ) : δ q y = target q x z ↔
    (↑(q.b*x) : ZMod q.minima.u) = ↑(q.a*y) ∧
    (↑(q.d*y) : ZMod q.minima.v) = ↑(q.b*z) ∧
    (↑(q.d*(x+y)) : ZMod q.minima.w) = ↑((q.a+q.b)*z) ∧
    (↑((q.b+q.d)*x) : ZMod q.minima.t) = ↑(q.a*(y+z)) := by
  rw [restriction,target,Shared.ends]
  simp only [Prod.mk.injEq,eq_sub_iff_add_eq, mul_add,Nat.cast_add]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨a.symm,b,(add_comm _ _).trans c,d.symm⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨a.symm,b⟩,(add_comm _ _).trans c,d.symm⟩

/-- The exact period of a change of the common coordinate. -/
def effective :=
  (Nat.lcm (Chain.denom q.minima.u q.a) (Chain.denom q.minima.v q.d)).lcm
    (Nat.lcm (Chain.denom q.minima.w q.d) (Chain.denom q.minima.t q.a))

theorem effective_pos : 0 < effective q :=
  Nat.lcm_pos (Nat.lcm_pos (Chain.denom_pos q.minima_pos.1 _) (Chain.denom_pos q.minima_pos.2.1 _))
    (Nat.lcm_pos (Chain.denom_pos q.minima_pos.2.2.1 _) (Chain.denom_pos q.minima_pos.2.2.2 _))

theorem kernel_iff (r : ℕ) : δ q r = 0 ↔ effective q ∣ r := by
  rw [restriction, effective]
  simp only [Prod.mk_eq_zero, ZMod.natCast_eq_zero_iff, Nat.lcm_dvd_iff,
    Chain.denom_dvd q.minima_pos.1, Chain.denom_dvd q.minima_pos.2.1,
    Chain.denom_dvd q.minima_pos.2.2.1, Chain.denom_dvd q.minima_pos.2.2.2,
    Nat.mul_comm r]

theorem divides : effective q ∣ period q :=
  (kernel_iff q _).mp (by rw [show (↑(period q) : Label q) = 0 from ZMod.natCast_self _, map_zero])

theorem kernel_size : Nat.card (δ q).ker = period q / effective q := by
  let f := ZMod.castHom (divides q) (ZMod (effective q))
  have he : (δ q).ker = f.toAddMonoidHom.ker := by
    ext y
    obtain ⟨r,rfl⟩ := ZMod.natCast_zmod_surjective y
    change δ q r = 0 ↔ f r = 0
    rw [kernel_iff, map_natCast, ZMod.natCast_eq_zero_iff]
  have hs : Function.Surjective f.toAddMonoidHom := ZMod.castHom_surjective (divides q)
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (δ q).ker
  rw [he, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ hs).toEquiv,
    Nat.card_zmod, Nat.card_zmod] at h
  rw [he]
  exact Nat.eq_div_of_mul_eq_right (effective_pos q).ne' h.symm

theorem cohomology_size : Nat.card (H₁ q) * effective q = q.minima.product := by
  have he := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (δ q).ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (δ q)).toEquiv,
    Nat.card_zmod, kernel_size] at he
  have hp := Nat.div_pos (Nat.le_of_dvd (period_pos q) (divides q)) (effective_pos q)
  have hr : Nat.card (δ q).range = effective q :=
    Nat.mul_right_cancel hp (he.symm.trans (Nat.mul_div_cancel' (divides q)).symm)
  rw [← hr, ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (δ q).range]
  simp only [Cells, Shared.Cells, Nat.card_prod, Nat.card_zmod, Profile.product, mul_assoc]

/-- The diagonal entries record the extracted prime products, one per
possible common label. -/
def operator (K : Caps) (x z : ℕ) : Matrix (Label q) (Label q) ℝ :=
  Matrix.diagonal fun y => signal q K x y.val z

variable {K : Caps} (hK : Ready q K)
include hK

theorem signal_eq (x y z : ℕ) : signal q K x y z =
    if δ q y = target q x z then (q.minima.product : ℝ) else 0 := by
  rw [Marked.signal_eq q K hK, Fin.prod_univ_four]
  change score q.abSum (q.b*x) (q.a*y) * score q.bdSum (q.d*y) (q.b*z) *
    score q.cdSum (q.d*(x+y)) ((q.a+q.b)*z) * score q.aeSum ((q.b+q.d)*x) (q.a*(y+z)) = _
  simp only [Shared.score_residue]
  have combine (P Q R S : Prop) [Decidable P] [Decidable Q] [Decidable R] [Decidable S]
      (A B C D : ℝ) : (if P then A else 0) * (if Q then B else 0) *
        (if R then C else 0) * (if S then D else 0) =
        if P ∧ Q ∧ R ∧ S then A*B*C*D else 0 := by
    split_ifs <;> simp_all
  rw [combine]
  exact if_congr (compatible q x y z).symm
    (by simp only [Profile.product, Chain.minima, Nat.cast_mul]) rfl

theorem nonzero (x y z : ℕ) : signal q K x y z ≠ 0 ↔ δ q y = target q x z := by
  have hm : (q.minima.product : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Profile.product_pos q.minima_pos).ne'
  rw [signal_eq q hK]
  split <;> simp_all

theorem trace_eq (x z : ℕ) [Decidable (defect q x z = 0)] :
    (operator q K x z).trace = if defect q x z = 0 then
      ((period q / effective q : ℕ) : ℝ) * q.minima.product else 0 := by
  classical
  rw [operator, Matrix.trace_diagonal, ← kernel_size]
  simp_rw [signal_eq q hK, ZMod.natCast_zmod_val]
  split
  · rename_i he
    obtain ⟨u,hu⟩ := (lift q x z).mp he
    rw [← hu]
    calc
      _ = ∑ y : Label q, if δ q y = 0 then (q.minima.product : ℝ) else 0 := by
        symm
        apply Fintype.sum_equiv (Equiv.addRight u)
        intro y
        change _ = if δ q (y+u) = δ q u then (q.minima.product : ℝ) else 0
        simp
      _ = _ := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : Nat.card (δ q).ker =
            (Finset.univ.filter (fun y : Label q => δ q y = 0)).card := by
          change Nat.card {y : Label q // δ q y = 0} = _
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [hcard]
  · rename_i he
    refine Finset.sum_eq_zero fun y _ => ite_eq_right ?_
    exact fun e => he ((lift q x z).mpr ⟨y,e⟩)

theorem trace_iff (x z : ℕ) :
    (operator q K x z).trace ≠ 0 ↔ defect q x z = 0 := by
  classical
  have hm := Profile.product_pos q.minima_pos
  have hp := Nat.div_pos (Nat.le_of_dvd (period_pos q) (divides q)) (effective_pos q)
  rw [trace_eq q hK]
  split
  · exact iff_of_true (by positivity) ‹_›
  · simp_all

theorem common_label (x z : ℕ) :
    (operator q K x z).trace ≠ 0 ↔
      ∃ y : ℕ, y < period q ∧ signal q K x y z ≠ 0 := by
  rw [trace_iff q hK, lift]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y.val, ZMod.val_lt y, (nonzero q hK ..).mpr (by rwa [ZMod.natCast_zmod_val])⟩
  · rintro ⟨y,_,hy⟩
    exact ⟨y,(nonzero q hK ..).mp hy⟩

end
end Curvy.ReturnClasses.Four
