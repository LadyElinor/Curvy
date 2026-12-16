module

public import Curvy.ReturnClasses.FourFaces

/-! # Endpoint elimination without unit hypotheses

The six labels form three opposite pairs. The four face conditions
separate the residual layers at each vertex. Eliminating the middle
coordinate leaves two endpoint divisibilities and two gcd tests.
-/

@[expose] public section
namespace Curvy.ReturnClasses.Four
open Companions ThreeSites Marked
noncomputable section

private theorem cancel {m a b x y : ℕ} (h : m ∣ a) (hc : m.Coprime b) :
    b*x ≡ a*y [MOD m] ↔ m ∣ x := by
  have he : a*y ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h _)
  constructor
  · intro g
    exact hc.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp (g.trans he))
  · intro g
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right g _)).trans he.symm

/-- No sign condition on the oriented determinant is used here. -/
theorem face_layers (t : Triple) (x y : ℕ) :
    (↑(t.b*x) : ZMod t.M) = ↑(t.a*y) ↔
      layer t.a ∣ x ∧ layer t.b ∣ y ∧ layer t.c ∣ x+y := by
  have h := Nat.Coprime.of_dvd (layer_dvd _) (layer_dvd _) t.cop
  have k := (Nat.Coprime.of_dvd (layer_dvd _) (layer_dvd _) t.cop_ac).mul_left
    (Nat.Coprime.of_dvd (layer_dvd _) (layer_dvd _) t.cop_bc)
  rw [ZMod.natCast_eq_natCast_iff, layers, ← Nat.modEq_and_modEq_iff_modEq_mul k,
    ← Nat.modEq_and_modEq_iff_modEq_mul h, and_assoc]
  refine and_congr (cancel (layer_dvd _) (t.cop.of_dvd_left (layer_dvd _)))
    (and_congr (Nat.ModEq.comm.trans (cancel (layer_dvd _) (t.cop.symm.of_dvd_left
      (layer_dvd _)))) ?_)
  rw [← Nat.ModEq.add_iff_right (Nat.ModEq.refl (n := layer t.c) (t.a*x)),
    ← add_mul, add_comm t.b t.a, t.add, ← mul_add, add_comm y x, Nat.ModEq.comm]
  exact cancel (layer_dvd _) (t.cop_ac.symm.of_dvd_left (layer_dvd _))

variable (q : Chain)

abbrev A := layer q.a
abbrev B := layer q.b
abbrev C := layer (q.a+q.b)
abbrev D := layer q.d
abbrev E := layer (q.b+q.d)
abbrev F := layer (q.a+q.b+q.d)

theorem six_layers (x y z : ℕ) :
    δ q y = target q x z ↔
      A q ∣ x ∧ D q ∣ z ∧ B q ∣ y ∧ F q ∣ x+y+z ∧ C q ∣ x+y ∧ E q ∣ y+z := by
  rw [compatible]
  change ((↑(q.abSum.b*x) : ZMod q.abSum.M) = ↑(q.abSum.a*y) ∧
    (↑(q.bdSum.b*y) : ZMod q.bdSum.M) = ↑(q.bdSum.a*z) ∧
    (↑(q.cdSum.b*(x+y)) : ZMod q.cdSum.M) = ↑(q.cdSum.a*z) ∧
    (↑(q.aeSum.b*x) : ZMod q.aeSum.M) = ↑(q.aeSum.a*(y+z))) ↔ _
  rw [face_layers q.abSum, face_layers q.bdSum, face_layers q.cdSum, face_layers q.aeSum]
  simp only [Chain.abSum, Chain.bdSum, Chain.cdSum, Chain.aeSum,
    A, B, C, D, E, F, add_assoc]
  tauto

/-- Only opposite labels can share a prime. -/
theorem cross_coprime : (Nat.lcm (B q) (F q)).Coprime (Nat.lcm (C q) (E q)) := by
  have hbc := Nat.Coprime.of_dvd (layer_dvd _) (layer_dvd _) q.abSum.cop_bc
  have hbe := Nat.Coprime.of_dvd (layer_dvd _) (layer_dvd _) q.bdSum.cop_ac
  have hfc := Nat.Coprime.of_dvd (layer_dvd _) (layer_dvd _) q.cdSum.cop_ac.symm
  have hfe := Nat.Coprime.of_dvd (layer_dvd _) (layer_dvd _) q.aeSum.cop_bc.symm
  change (layer (q.a+(q.b+q.d))).Coprime (E q) at hfe
  rw [← add_assoc] at hfe
  exact Nat.Coprime.of_dvd (Nat.lcm_dvd_mul _ _) (Nat.lcm_dvd_mul _ _)
    ((hbc.mul_right hbe).mul_left (hfc.mul_right hfe))

theorem effective_eq : effective q = Nat.lcm (B q) (F q) * Nat.lcm (C q) (E q) := by
  have eq (r : ℕ) : effective q ∣ r ↔ Nat.lcm (B q) (F q) * Nat.lcm (C q) (E q) ∣ r := by
    have h0 : target q 0 0 = 0 := by simp [target,Shared.ends]
    rw [← kernel_iff, ← h0, six_layers, ← (cross_coprime q).lcm_eq_mul]
    simp [Nat.lcm_dvd_iff, and_assoc]
  exact Nat.dvd_antisymm ((eq _).mpr dvd_rfl) ((eq _).mp dvd_rfl)


private theorem pair {m n x z : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∃ y : ℕ, m ∣ x+y ∧ n ∣ z+y) ↔ x ≡ z [MOD m.gcd n] := by
  constructor
  · rintro ⟨y, h, k⟩
    have l := Nat.modEq_zero_iff_dvd.mpr (dvd_trans (Nat.gcd_dvd_left m n) h)
    have r := Nat.modEq_zero_iff_dvd.mpr (dvd_trans (Nat.gcd_dvd_right m n) k)
    exact Nat.ModEq.add_right_cancel' y (l.trans r.symm)
  · intro h
    obtain ⟨t,hx,hz⟩ := Nat.chineseRemainder' h
    have ht : t ≤ m.lcm n*t := Nat.le_mul_of_pos_left _ (Nat.lcm_pos hm hn)
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le ht
    have h1 : m ∣ t+y := by rw [← hy]; exact dvd_mul_of_dvd_left (Nat.dvd_lcm_left ..) _
    have h2 : n ∣ t+y := by rw [← hy]; exact dvd_mul_of_dvd_left (Nat.dvd_lcm_right ..) _
    exact ⟨y, ((hx.add_right y).dvd_iff dvd_rfl).mp h1, ((hz.add_right y).dvd_iff dvd_rfl).mp h2⟩

/-- The exact obstruction on the endpoints alone. -/
def passes (x z : ℕ) : Prop :=
  A q ∣ x ∧ D q ∣ z ∧ (B q).gcd (F q) ∣ x+z ∧ x ≡ z [MOD (C q).gcd (E q)]

theorem eliminate (x z : ℕ) : defect q x z = 0 ↔ passes q x z := by
  have bp : 0 < B q := layer_pos q.hb
  have fp : 0 < F q := layer_pos q.cdSum.hc
  have cp : 0 < C q := layer_pos q.abSum.hc
  have ep : 0 < E q := layer_pos q.bdSum.hc
  rw [lift]
  constructor
  · rintro ⟨y,hy⟩
    have hy' : δ q (y.val : ℕ) = target q x z := by rwa [ZMod.natCast_zmod_val]
    obtain ⟨ha,hd,hb,hf,hc,he⟩ := (six_layers q x y.val z).mp hy'
    rw [show x+y.val+z = x+z+y.val by omega] at hf
    rw [add_comm y.val z] at he
    exact ⟨ha, hd, (Nat.dvd_add_left (dvd_trans (Nat.gcd_dvd_left _ _) hb)).mp
      (dvd_trans (Nat.gcd_dvd_right _ _) hf), (pair cp ep).mp ⟨y.val,hc,he⟩⟩
  · rintro ⟨ha,hd,hs,hxz⟩
    obtain ⟨u,hu,hf⟩ := (pair (x := 0) (z := x+z) bp fp).mpr
      (Nat.modEq_zero_iff_dvd.mpr hs).symm
    rw [zero_add] at hu
    obtain ⟨v,hc,he⟩ := (pair cp ep).mpr hxz
    obtain ⟨y,hy,hv⟩ := Nat.chineseRemainder (cross_coprime q) u v
    refine ⟨↑y,(six_layers q x y z).mpr ⟨ha,hd,?_,?_,?_,?_⟩⟩
    · exact (hy.dvd_iff (Nat.dvd_lcm_left _ _)).mpr hu
    · rw [show x+y+z = x+z+y by omega]
      exact ((hy.add_left _).dvd_iff (Nat.dvd_lcm_right _ _)).mpr hf
    · exact ((hv.add_left _).dvd_iff (Nat.dvd_lcm_left _ _)).mpr hc
    · rw [add_comm y z]
      exact ((hv.add_left _).dvd_iff (Nat.dvd_lcm_right _ _)).mpr he

theorem trace_passes {K : Caps} (hK : Ready q K) (x z : ℕ) :
    (operator q K x z).trace ≠ 0 ↔ passes q x z :=
  (trace_iff q hK x z).trans (eliminate q x z)

/-- A nonempty fiber gives exactly one class modulo the effective period. -/
theorem same_image (u v : ℕ) : δ q u = δ q v ↔ u ≡ v [MOD effective q] := by
  wlog h : u ≤ v generalizing u v
  · exact Eq.comm.trans ((this v u (by omega)).trans Nat.ModEq.comm)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add, map_add, Nat.left_modEq_add_iff, ← kernel_iff, eq_comm,
    add_eq_left, eq_comm]

end
end Curvy.ReturnClasses.Four
