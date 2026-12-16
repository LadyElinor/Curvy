module

public import Curvy.ReturnClasses.PrimitiveTrace
public import Curvy.ReturnClasses.BlockExterior

/-! # Exactly when can the unmarked data decide the arithmetic test?

Even on positive primitive candidates, forgetting the mixed coefficient
loses the test as soon as one numerical label has a repeated prime.
-/

@[expose] public section
namespace Curvy.ReturnClasses.Four
open Companions Marked Geometry Contour Polynomial
noncomputable section

/-- Keep both polynomial axes at every prime, the full exterior section
space and the signed coefficients for every test and every repetition. -/
abbrev Observations := (Nat.Primes → ℤ[X] × ℤ[X]) ×
  Submodule Geometry.E (Geometry.E × Geometry.E) × ((ℝ → ℝ) → Packet → ℂ)

variable (q : Chain) (K : Caps)

def observe (x y z : ℕ) : Observations :=
  (fun p => ((polynomialAt q K x y z p).eval 0,
    (polynomialAt q K x y z p).map (evalRingHom 0)),
    domain q K x y z, signed q K x y z)

theorem forget (x y z : ℕ) :
    observe q K x y z = ((fun _ => (1-X,1-X)), Descent.sections 0, Descent.signedCoefficient 0) := by
  unfold observe
  rw [domain_eq q K x y z 0,funext (signed_eq q K x y z 0)]
  congr 1
  funext p
  let _ : NeZero p.val := ⟨p.property.ne_zero⟩
  exact Prod.ext (PrimeBlock.x_axis ..) (PrimeBlock.y_axis ..)

def decodes : Prop :=
  ∃ P : Observations → Prop, ∀ x y z, legal q x y z →
    (P (observe q K x y z) ↔ signal q K x y z ≠ 0)

def squarefreeLabels : Prop :=
  Squarefree q.a ∧ Squarefree q.d ∧ Squarefree q.b ∧
  Squarefree (q.a+q.b+q.d) ∧ Squarefree (q.a+q.b) ∧ Squarefree (q.b+q.d)

theorem clean_iff : squarefreeLabels q ↔
    A q = 1 ∧ D q = 1 ∧ B q = 1 ∧ F q = 1 ∧ C q = 1 ∧ E q = 1 :=
  and_congr (layer_eq_one q.ha).symm (and_congr (layer_eq_one q.hd).symm
    (and_congr (layer_eq_one q.hb).symm (and_congr (layer_eq_one q.cdSum.hc).symm
      (and_congr (layer_eq_one q.abSum.hc).symm (layer_eq_one q.bdSum.hc).symm))))

/-- Consecutive large y are possible with x = 1. Make z one more than
a multiple of all three relevant layers and of y and 1+y. -/
private theorem probes (y : ℕ) (h : q.b < y) :
    ∃ t : ℕ, legal q 1 y (t+1) ∧ D q ∣ t ∧ E q ∣ t ∧ F q ∣ t := by
  let m := D q * E q * F q
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos (layer_pos q.hd)
    (layer_pos q.bdSum.hc)) (layer_pos q.cdSum.hc)
  let t := q.d * y * (1+y) * m
  have ht : q.d*y ≤ t := by
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+y)).trans (Nat.le_mul_of_pos_right _ hm)
  have hc : t.Coprime (t+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hu : y ∣ t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left y _) _) _
  have hv : 1+y ∣ t := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd : m ∣ t := dvd_mul_left _ _
  refine ⟨t,⟨Nat.one_pos,by omega,Nat.succ_pos _,⟨?_,?_⟩, Nat.coprime_one_left _,
    hc.of_dvd_left hu, hc.of_dvd_left hv, Nat.coprime_one_left _⟩,
    dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hd,
    dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hd, dvd_trans (dvd_mul_left _ _) hd⟩
  · rw [mul_one]
    exact h.trans_le (Nat.le_mul_of_pos_left y q.ha)
  · exact (Nat.lt_succ_of_le ht).trans_le (Nat.le_mul_of_pos_left _ q.hb)

variable {K} (hK : Ready q K)
include hK

/-- Being constant on the successful candidates alone would be vacuous.
Require the decoder to handle every positive primitive candidate. -/
theorem decodes_iff : decodes q K ↔ squarefreeLabels q := by
  rw [clean_iff]
  constructor
  · rintro ⟨P,hP⟩
    obtain ⟨u,w,hw,_⟩ := (minimum q hK).1
    obtain ⟨v,hl,hs⟩ := (primitive_iff q hK u w).mp hw
    have yes := (hP u v w hl).mpr hs
    rw [forget] at yes
    have all (y : ℕ) (hy : q.b < y) :
        A q ∣ 1 ∧ D q ∣ 1 ∧ B q ∣ y ∧ F q ∣ 1+y+1 ∧ C q ∣ 1+y ∧ E q ∣ y+1 := by
      obtain ⟨t,h,hd,he,hf⟩ := probes q y hy
      have hn := (hP 1 y (t+1) h).mp (by rw [forget]; exact yes)
      obtain ⟨ha,hz,hb,hs,hc,hw⟩ := (six_layers q ..).mp ((nonzero q hK ..).mp hn)
      rw [show 1+y+(t+1) = t+(1+y+1) by omega] at hs
      rw [show y+(t+1) = t+(y+1) by omega] at hw
      exact ⟨ha,(Nat.dvd_add_right hd).mp hz,hb,(Nat.dvd_add_right hf).mp hs,hc,
        (Nat.dvd_add_right he).mp hw⟩
    obtain ⟨ha,hd,hb,hf,hc,he⟩ := all (q.b+1) (by omega)
    obtain ⟨_,_,hb',hf',hc',he'⟩ := all (q.b+1+1) (by omega)
    simp only [← add_assoc] at hf hc hf' hc'
    exact ⟨Nat.dvd_one.mp ha, Nat.dvd_one.mp hd, Nat.dvd_one.mp ((Nat.dvd_add_right hb).mp hb'),
      Nat.dvd_one.mp ((Nat.dvd_add_right hf).mp hf'), Nat.dvd_one.mp ((Nat.dvd_add_right hc).mp hc'),
      Nat.dvd_one.mp ((Nat.dvd_add_right he).mp he')⟩
  · rintro ⟨ha,hd,hb,hf,hc,he⟩
    refine ⟨fun _ => True,fun x y z _ => ?_⟩
    simp only [nonzero q hK, six_layers, ha,hd,hb,hf,hc,he,one_dvd,and_true]

/-- At any ready precision one can exhibit both outcomes within the
same diagram, even after restricting to oriented primitive assignments. -/
theorem collision (h : ¬ squarefreeLabels q) :
    ∃ x y z u v w, legal q x y z ∧ legal q u v w ∧
      observe q K x y z = observe q K u v w ∧
      signal q K x y z ≠ 0 ∧ signal q K u v w = 0 := by
  obtain ⟨x,z,ht,_⟩ := (minimum q hK).1
  obtain ⟨y,hl,hs⟩ := (primitive_iff q hK x z).mp ht
  have bad : ∃ u v w, legal q u v w ∧ signal q K u v w = 0 := by
    by_contra! hn
    exact h ((decodes_iff q hK).mp ⟨fun _ => True, fun u v w hw => iff_of_true trivial
      (hn u v w hw)⟩)
  obtain ⟨u,v,w,hp,hf⟩ := bad
  exact ⟨x,y,z,u,v,w,hl,hp,by rw [forget,forget],hs,hf⟩

end
end Curvy.ReturnClasses.Four
