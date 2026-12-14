module

public import Curvy.ReturnClasses.Arithmetic

/-! # Four exact relations in one finite complex

Use a separate prime coordinate for each incidence with a relation.
The four pairs of markings come from just three integers x,y,z.
-/

@[expose] public section
namespace Curvy.ReturnClasses
open Companions ThreeSites
noncomputable section

def face (q : Chain) : Fin 4 → Triple := ![q.abSum,q.bdSum,q.cdSum,q.aeSum]
def left (x y : ℕ) : Fin 4 → ℕ := ![x,y,x+y,x]
def right (y z : ℕ) : Fin 4 → ℕ := ![y,z,z,y+z]

abbrev Incidence (q : Chain) := Σ j, Place (face q j)

def diagram (q : Chain) : Family (Incidence q) where
  p i := (places (face q i.1)).p i.2
  depth i := (places (face q i.1)).depth i.2
  pos i := (places (face q i.1)).pos i.2

def incoming (q : Chain) (x y : ℕ) (i : Incidence q) := (face q i.1).b * left x y i.1
def outgoing (q : Chain) (y z : ℕ) (i : Incidence q) := (face q i.1).a * right y z i.1

def joint (q : Chain) (x y z : ℕ) :=
  (diagram q).readout (incoming q x y) (outgoing q y z)

/-- Order counts incidences. The radical of the diagram counts distinct primes. -/
theorem diagram_order (q : Chain) :
    Nat.card (diagram q).Cohomology = q.minima.product := by
  rw [Family.size,Fintype.prod_sigma]
  calc
    _ = ∏ j, (face q j).M := by
      apply Finset.prod_congr rfl
      intro j _
      rw [← class_order,Family.size]
      rfl
    _ = _ := by rw [Fin.prod_univ_four]; rfl

variable {q : Chain} {m : Profile} {x y z : ℕ}

theorem gluing (h : q.realizes m x y z) :
    (diagram q).obstruction (incoming q x y) (outgoing q y z) = 0 ↔ q.reuses x y z := by
  rw [Family.vanish,Sigma.forall]
  let marks (j : Fin 4) := (places (face q j)).obstruction
    (fun _ => (face q j).b * left x y j) (fun _ => (face q j).a * right y z j)
  have ha : (∀ j, marks j = 0) ↔ q.reuses x y z := by
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    exact and_congr (class_test q.abSum h.1)
      (and_congr (class_test q.bdSum h.2.1)
        (and_congr (class_test q.cdSum h.2.2.1) (class_test q.aeSum h.2.2.2)))
  exact Iff.trans (forall_congr' fun j => ((places (face q j)).vanish _ _).symm) ha

theorem joint_eq (h : q.realizes m x y z) [Decidable (q.reuses x y z)] :
    joint q x y z = if q.reuses x y z then (q.minima.product : ℝ) else 0 := by
  classical
  rw [joint,Family.detect,diagram_order]
  exact if_congr (gluing h) rfl rfl

theorem joint_iff (h : q.realizes m x y z) : joint q x y z ≠ 0 ↔ q.reuses x y z := by
  classical
  have hpos : (q.minima.product : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Profile.product_pos q.minima_pos).ne'
  rw [joint_eq h]
  split <;> simp_all

theorem joint_exists (q : Chain) :
    ∃ (m : Profile) (x y z : ℕ), m.positive ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      primitive x y z ∧ q.realizes m x y z ∧ joint q x y z ≠ 0 := by
  obtain ⟨_,_,m,hm,_,_,x,y,z,hx,hy,hz,h,hr,hp⟩ := q.exists_shared
  exact ⟨m,x,y,z,hm,hx,hy,hz,hp,h,(joint_iff h).mpr hr⟩

private theorem one_layer (t : Triple) {p : ℕ} (hp : p.Prime) :
    t.D.factorization p ≤ 1 := by
  unfold Triple.D radical
  rw [Nat.factorization_prod_apply (fun _ hi => (Nat.prime_of_mem_primeFactors hi).ne_zero)]
  have away (r : ℕ) (hr : r ∈ t.N.primeFactors) (hrp : r ≠ p) :
      r.factorization p = 0 := by
    rw [(Nat.prime_of_mem_primeFactors hr).factorization,Finsupp.single_eq_of_ne hrp.symm]
  by_cases h : p ∈ t.N.primeFactors
  · rw [Finset.sum_eq_single_of_mem _ h away,hp.factorization_self]
  · rw [Finset.sum_eq_zero (fun r hr => away r hr (fun e => h (e ▸ hr)))]
    exact Nat.zero_le _

private theorem inherited (t : Triple) {p k w : ℕ} (hp : p.Prime)
    (hc : p^(k+1) ∣ t.c) (hw : t.c ∣ t.D*w) : p^k ∣ w := by
  by_cases h : w = 0
  · rw [h]; exact dvd_zero _
  have hh := (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero t.D_pos.ne' h)).mp
    (dvd_trans hc hw)
  rw [Nat.factorization_mul t.D_pos.ne' h,Finsupp.add_apply] at hh
  exact (hp.pow_dvd_iff_le_factorization h).mpr (by have := one_layer t hp; omega)

/-- Shared prime powers of intermediate sums force a local trace equality
even if the intermediate sums have different numerical labels. -/
theorem common_return (h : q.realizes m x y z) (hj : joint q x y z ≠ 0)
    {p k : ℕ} [NeZero p] (hp : p.Prime)
    (hc : p^(k+1) ∣ q.a+q.b) (he : p^(k+1) ∣ q.b+q.d) :
    pairing p k x z = (Nat.card (H p k) : ℝ) := by
  have hr := (joint_iff h).mp hj
  have l := inherited q.abSum hp hc hr.1.2.2
  have r := inherited q.bdSum hp he hr.2.1.2.2
  rw [← pairing_cancel p k x y z,pairing_class,slot_zero]
  exact (Nat.modEq_zero_iff_dvd.mpr l).trans (Nat.modEq_zero_iff_dvd.mpr r).symm

/-- For unequal endpoints even all common moduli together admit a positive
normalized gap below one. This tests only the projected constraint. There
is no assertion that a middle coordinate lifts these two witnesses. -/
theorem endpoint_limit (q : Chain) (hne : q.a ≠ q.d) :
    ∃ x z : ℕ, 0 < x ∧ 0 < z ∧ q.d*x < q.a*z ∧ q.a*z < q.d*x + q.a*q.d ∧
      ∀ L : ℕ, L ∣ q.a+q.b → L ∣ q.b+q.d → x ≡ z [MOD L] := by
  have ha := q.ha
  have hd := q.hd
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨2*q.a-1,2*q.d-1,by omega,by omega,?_,?_,?_⟩
    · rw [Nat.mul_sub,Nat.mul_sub]
      have eq : q.d*(2*q.a) = q.a*(2*q.d) := by ring
      have h' : q.d ≤ q.d*(2*q.a) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · rw [Nat.mul_sub,Nat.mul_sub]
      have eq : q.d*(2*q.a) = q.a*(2*q.d) := by ring
      have h' : q.d ≤ q.a*q.d := Nat.le_mul_of_pos_left _ ha
      omega
    · intro L hc he
      have had : q.a ≡ q.d [MOD L] := by
        apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl q.b)
        rw [add_comm q.d q.b]
        exact (Nat.modEq_zero_iff_dvd.mpr hc).trans (Nat.modEq_zero_iff_dvd.mpr he).symm
      exact Nat.ModEq.sub (by omega) (by omega) (had.mul_left 2) (Nat.ModEq.refl 1)
  · refine ⟨1,1,Nat.one_pos,Nat.one_pos,by simpa,?_,fun _ _ _ => Nat.ModEq.refl _⟩
    have h' : q.a ≤ q.a*q.d := Nat.le_mul_of_pos_right _ hd
    omega

end
end Curvy.ReturnClasses
