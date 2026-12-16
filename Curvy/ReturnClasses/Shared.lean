module

public import Curvy.ReturnClasses.ArithmeticSupport

/-! # Contracting two relations along one shared label

Take the first two faces of a chain. Their residual congruences use one
common coordinate. The cokernel of its two restrictions measures whether
the endpoint data can come from the same coordinate. The finite trace
sums products of mixed determinant coefficients over this coordinate.
-/

@[expose] public section
namespace Curvy.ReturnClasses.Shared
open ThreeSites Companions
noncomputable section

/-- The extracted determinant product tests a residue equality without
requiring either order of its marks. -/
theorem score_residue (t : Triple) (u v : ℕ) :
    score t u v = if (u : ZMod t.M) = (v : ZMod t.M) then (t.M : ℝ) else 0 := by
  classical
  rw [score, Family.detect, class_order]
  apply if_congr _ rfl rfl
  rw [Family.vanish, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd,
    t.repeats_product, Nat.cast_prod]
  constructor
  · intro h
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hn
      exact (Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq) hn).isCoprime
    · exact fun p hp => Nat.modEq_iff_dvd.mp (h ⟨p,hp⟩)
  · intro h p
    apply Nat.modEq_iff_dvd.mpr
    exact dvd_trans (Finset.dvd_prod_of_mem
      (fun i => ((i ^ (t.N.factorization i - 1) : ℕ) : ℤ)) p.property) h

abbrev Cells (m n : ℕ) := ZMod m × ZMod n
abbrev Middle (m n : ℕ) := ZMod (Nat.lcm m n)

/-- One middle label, restricted to the two faces with their opposite
endpoint coefficients. Reverse the sign of the second minor throughout. -/
def differential (m n a d : ℕ) : Middle m n →+ Cells m n where
  toFun y := (a * ZMod.castHom (Nat.dvd_lcm_left m n) (ZMod m) y,
    d * ZMod.castHom (Nat.dvd_lcm_right m n) (ZMod n) y)
  map_zero' := by simp
  map_add' := by intro x y; simp only [map_add, mul_add, Prod.mk_add_mk]

def ends (m n b x z : ℕ) : Cells m n := (↑(b*x), ↑(b*z))

theorem restriction (m n a d y : ℕ) :
    differential m n a d y = (↑(a*y), ↑(d*y)) := by
  simp only [differential, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_natCast, Nat.cast_mul]

abbrev H₁ (m n a d : ℕ) := Cells m n ⧸ (differential m n a d).range

def obstruction (m n a b d x z : ℕ) : H₁ m n a d :=
  QuotientAddGroup.mk' (differential m n a d).range (ends m n b x z)

theorem change (m n a b d x z : ℕ) (y t : Middle m n) :
    (ends m n b x z - differential m n a d (y+t)) =
      (ends m n b x z - differential m n a d y) - differential m n a d t := by
  rw [map_add, sub_add_eq_sub_sub]

theorem representative (m n a b d x z : ℕ) (y : Middle m n) :
    QuotientAddGroup.mk' (differential m n a d).range
      (ends m n b x z - differential m n a d y) = obstruction m n a b d x z := by
  have hz : QuotientAddGroup.mk' (differential m n a d).range
      (differential m n a d y) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨y,rfl⟩
  rw [map_sub, hz, sub_zero, obstruction]

theorem lift (m n a b d x z : ℕ) :
    obstruction m n a b d x z = 0 ↔
      ∃ y, differential m n a d y = ends m n b x z :=
  QuotientAddGroup.eq_zero_iff _

variable (q : Chain)

abbrev Label := Middle q.abSum.M q.bdSum.M
instance : NeZero (Nat.lcm q.abSum.M q.bdSum.M) :=
  ⟨(Nat.lcm_pos q.abSum.M_pos q.bdSum.M_pos).ne'⟩

def level (t : Triple) (k : ℕ) := ∀ i : Place t, t.N.factorization i.val ≤ k

def weight (k l x y z : ℕ) : ℝ :=
  Support.readout k q.abSum (q.b*x) (q.a*y) * Support.readout l q.bdSum (q.d*y) (q.b*z)

def trace (k l x z : ℕ) : ℝ :=
  ∑ y : Label q, weight q k l x y.val z

/-- Both operators act on the same basis of residues of the middle coordinate. -/
def leftOp (k x : ℕ) : Matrix (Label q) (Label q) ℝ :=
  Matrix.diagonal fun y => Support.readout k q.abSum (q.b*x) (q.a*y.val)

def rightOp (l z : ℕ) : Matrix (Label q) (Label q) ℝ :=
  Matrix.diagonal fun y => Support.readout l q.bdSum (q.d*y.val) (q.b*z)

theorem matrix_trace (k l x z : ℕ) :
    (leftOp q k x * rightOp q l z).trace = trace q k l x z := by
  simp [leftOp, rightOp, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, trace, weight]

abbrev δ := differential q.abSum.M q.bdSum.M q.a q.d
abbrev target (x z : ℕ) := ends q.abSum.M q.bdSum.M q.b x z
def defect (x z : ℕ) := obstruction q.abSum.M q.bdSum.M q.a q.b q.d x z

variable {k l : ℕ} (hk : level q.abSum k) (hl : level q.bdSum l)
include hk hl

theorem weight_eq (x y z : ℕ) :
    weight q k l x y z =
      if δ q y = target q x z then (q.abSum.M : ℝ) * q.bdSum.M else 0 := by
  rw [weight, Support.score_eq k q.abSum hk, Support.score_eq l q.bdSum hl,
    score_residue, score_residue, δ, restriction, target, ends]
  simp only [Prod.mk.injEq]
  split_ifs <;> grind

/-- Each lift has the same weight. If a lift exists, its translates by
the kernel are exactly the other lifts. -/
theorem trace_eq (x z : ℕ) [Decidable (defect q x z = 0)] :
    trace q k l x z = if defect q x z = 0 then
      (Nat.card (δ q).ker : ℝ) * ((q.abSum.M : ℝ) * q.bdSum.M) else 0 := by
  classical
  unfold trace
  simp_rw [weight_eq q hk hl, ZMod.natCast_zmod_val]
  split
  · rename_i he
    obtain ⟨u,hu⟩ : ∃ u, δ q u = target q x z := (lift ..).mp he
    rw [← hu]
    let w := (q.abSum.M : ℝ) * q.bdSum.M
    calc
      _ = ∑ y : Label q, if δ q y = 0 then w else 0 := by
        symm
        apply Fintype.sum_equiv (Equiv.addRight u)
        intro y
        change _ = if δ q (y+u) = δ q u then w else 0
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
    exact fun e => he ((lift ..).mpr ⟨y,e⟩)

theorem trace_iff (x z : ℕ) :
    trace q k l x z ≠ 0 ↔ defect q x z = 0 := by
  classical
  have ha := q.abSum.M_pos
  have hb := q.bdSum.M_pos
  have hc : 0 < Nat.card (δ q).ker := Nat.card_pos
  rw [trace_eq q hk hl]
  split
  · exact iff_of_true (by positivity) ‹_›
  · simp_all

theorem common_label (x z : ℕ) :
    trace q k l x z ≠ 0 ↔ ∃ y : ℕ, y < q.abSum.M.lcm q.bdSum.M ∧
      weight q k l x y z ≠ 0 := by
  have ha := q.abSum.M_pos
  have hb := q.bdSum.M_pos
  rw [trace_iff q hk hl, defect, lift]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y.val, ZMod.val_lt y, ?_⟩
    rw [weight_eq q hk hl, ZMod.natCast_zmod_val, ite_eq_left hy]
    positivity
  · rintro ⟨y,_,hy⟩
    rw [weight_eq q hk hl] at hy
    exact ⟨y, by_contra fun h => hy (ite_eq_right h)⟩

theorem stable_trace {k' l' : ℕ} (hk' : level q.abSum k') (hl' : level q.bdSum l')
    (x z : ℕ) : trace q k l x z = trace q k' l' x z := by
  classical
  rw [trace_eq q hk hl, trace_eq q hk' hl']

omit hk hl in
theorem eventually_trace :
    ∀ᶠ p : ℕ × ℕ in Filter.atTop, ∀ x z,
      trace q p.1 p.2 x z ≠ 0 ↔ defect q x z = 0 := by
  filter_upwards [Filter.eventually_ge_atTop (q.abSum.N, q.bdSum.N)] with p hp
  exact trace_iff q (fun i => (Support.sufficient q.abSum i).trans hp.1)
    (fun i => (Support.sufficient q.bdSum i).trans hp.2)

end
end Curvy.ReturnClasses.Shared
