module

public import Curvy.Companions.Symbols

/-! # Companions for both parenthesizations of a sum

The four ordered pairs are (a,b), (b,d), (a+b,d), (a,b+d).
A single assignment (x,y,z) supplies all four companion pairs.
The two balance equations below characterize integral realizability.
-/

@[expose] public section
namespace Curvy.Companions
open ThreeSites
noncomputable section

structure Chain where
  a : ℕ
  b : ℕ
  d : ℕ
  ha : 0 < a
  hb : 0 < b
  hd : 0 < d
  ab : a.Coprime b
  bd : b.Coprime d
  cd : (a+b).Coprime d
  ae : a.Coprime (b+d)

/-- Oriented determinants, in the order specified in the module header. -/
structure Profile where
  u : ℕ
  v : ℕ
  w : ℕ
  t : ℕ

def Profile.positive (m : Profile) : Prop :=
  0 < m.u ∧ 0 < m.v ∧ 0 < m.w ∧ 0 < m.t

def Profile.scale (m : Profile) (k : ℕ) : Profile :=
  ⟨k*m.u, k*m.v, k*m.w, k*m.t⟩

def Profile.product (m : Profile) := m.u * m.v * m.w * m.t

lemma Profile.product_pos {m : Profile} (h : m.positive) : 0 < m.product :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h.1 h.2.1) h.2.2.1) h.2.2.2

/-- Coprimality is required separately on the four input pairs. -/
def primitive (x y z : ℕ) : Prop :=
  x.Coprime y ∧ y.Coprime z ∧ (x+y).Coprime z ∧ x.Coprime (y+z)

namespace Chain
variable (q : Chain)

def abSum : Triple := ⟨q.a, q.b, _, q.ha, q.hb, rfl, q.ab⟩
def bdSum : Triple := ⟨q.b, q.d, _, q.hb, q.hd, rfl, q.bd⟩
def cdSum : Triple :=
  ⟨q.a+q.b, q.d, _, Nat.add_pos_left q.ha _, q.hd, rfl, q.cd⟩
def aeSum : Triple :=
  ⟨q.a, q.b+q.d, _, q.ha, Nat.add_pos_left q.hb _, rfl, q.ae⟩

def minima : Profile := ⟨q.abSum.M, q.bdSum.M, q.cdSum.M, q.aeSum.M⟩

theorem minima_pos : q.minima.positive :=
  ⟨q.abSum.M_pos,q.bdSum.M_pos,q.cdSum.M_pos,q.aeSum.M_pos⟩

def admissible (m : Profile) : Prop :=
  q.abSum.M ∣ m.u ∧ q.bdSum.M ∣ m.v ∧ q.cdSum.M ∣ m.w ∧ q.aeSum.M ∣ m.t

def realizes (m : Profile) (x y z : ℕ) : Prop :=
  q.a*y = q.b*x + m.u ∧ q.b*z = q.d*y + m.v ∧
  (q.a+q.b)*z = q.d*(x+y) + m.w ∧ q.a*(y+z) = (q.b+q.d)*x + m.t

def balanced (m : Profile) : Prop :=
  q.b*m.w = q.d*m.u + (q.a+q.b)*m.v ∧
  q.b*m.t = (q.b+q.d)*m.u + q.a*m.v

def reuses (x y z : ℕ) : Prop :=
  q.abSum.reuses x y ∧ q.bdSum.reuses y z ∧
  q.cdSum.reuses (x+y) z ∧ q.aeSum.reuses x (y+z)

def minimizes (x y z : ℕ) : Prop :=
  q.abSum.minimizes x y ∧ q.bdSum.minimizes y z ∧
  q.cdSum.minimizes (x+y) z ∧ q.aeSum.minimizes x (y+z)

variable {q} {m : Profile} {x y z : ℕ}

theorem realizes.reuse_iff (h : q.realizes m x y z) :
    q.reuses x y z ↔ q.admissible m :=
  and_congr (q.abSum.determinant_iff h.1)
    (and_congr (q.bdSum.determinant_iff h.2.1)
      (and_congr (q.cdSum.determinant_iff h.2.2.1) (q.aeSum.determinant_iff h.2.2.2)))

theorem realizes.balance (h : q.realizes m x y z) : q.balanced m := by
  obtain ⟨hu,hv,hw,ht⟩ := h
  constructor
  · linarith only [congrArg (fun n => q.d*n) hu, congrArg (fun n => (q.a+q.b)*n) hv,
      congrArg (fun n => q.b*n) hw]
  · linarith only [congrArg (fun n => (q.b+q.d)*n) hu, congrArg (fun n => q.a*n) hv,
      congrArg (fun n => q.b*n) ht]

lemma balanced.closure (h : q.balanced m) : m.u + m.w = m.v + m.t := by
  apply Nat.mul_left_cancel q.hb
  linarith only [h.1,h.2]

theorem realizes.shift (h : q.realizes m x y z) (j : ℕ) :
    q.realizes m (x+j*q.a) (y+j*q.b) (z+j*q.d) := by
  refine ⟨q.abSum.translated h.1 j, q.bdSum.translated h.2.1 j, ?_, ?_⟩
  · rw [show x+j*q.a+(y+j*q.b) = x+y+j*(q.a+q.b) by ring]
    exact q.cdSum.translated h.2.2.1 j
  · rw [show y+j*q.b+(z+j*q.d) = y+z+j*(q.b+q.d) by ring]
    exact q.aeSum.translated h.2.2.2 j

/-- A strip representative for the first edge determines the entire assignment.
The first balance equation guarantees integrality of the third coordinate. -/
theorem balanced.lift (h : q.balanced m) (hm : m.positive) :
    ∃ x y z, 0 < x ∧ x ≤ q.a ∧ 0 < y ∧ 0 < z ∧ q.realizes m x y z := by
  obtain ⟨x,y,hx,hxa,hy,hu⟩ := q.abSum.represent m.u hm.1
  change q.a*y = q.b*x+m.u at hu
  have hd : q.b ∣ q.d*y + m.v := by
    apply q.ab.symm.dvd_of_dvd_mul_left
    rw [← Nat.dvd_add_left (dvd_mul_right q.b m.v)]
    refine ⟨q.d*x + m.w, ?_⟩
    linarith only [congrArg (fun n => q.d*n) hu,h.1]
  obtain ⟨z,hz⟩ := hd
  have hp : 0 < z := Nat.pos_of_ne_zero fun he => by
    rw [he,mul_zero] at hz
    exact (Nat.add_pos_right (q.d*y) hm.2.1).ne hz.symm
  refine ⟨x,y,z,hx,hxa,hy,hp,hu,hz.symm,?_,?_⟩
  · apply Nat.mul_left_cancel q.hb
    linarith only [congrArg (fun n => q.d*n) hu, congrArg (fun n => (q.a+q.b)*n) hz,h.1]
  · apply Nat.mul_left_cancel q.hb
    linarith only [congrArg (fun n => (q.b+q.d)*n) hu, congrArg (fun n => q.a*n) hz,h.2]

theorem spectrum (hm : m.positive) :
    (∃ x y z, 0 < x ∧ 0 < y ∧ 0 < z ∧ q.realizes m x y z ∧ q.reuses x y z) ↔
      q.balanced m ∧ q.admissible m := by
  constructor
  · rintro ⟨x,y,z,_,_,_,h,hr⟩
    exact ⟨h.balance,h.reuse_iff.mp hr⟩
  · rintro ⟨h,ha⟩
    obtain ⟨x,y,z,hx,_,hy,hz,hr⟩ := h.lift hm
    exact ⟨x,y,z,hx,hy,hz,hr,hr.reuse_iff.mpr ha⟩

private lemma edge (r : Triple) {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hp : i.Coprime j) (e : r.a*j = r.b*i+r.M) : r.minimizes i j := by
  refine ⟨⟨hi,hj,(r.determinant_iff e).mpr (dvd_refl _),?_⟩,hp,?_⟩
  · rw [e]; exact Nat.lt_add_of_pos_right r.M_pos
  · rw [r.gap_formula e,r.step_eq]

theorem minimizes_iff :
    q.minimizes x y z ↔ 0 < x ∧ 0 < y ∧ 0 < z ∧
      q.realizes q.minima x y z ∧ primitive x y z := by
  constructor
  · rintro ⟨i,j,k,l⟩
    exact ⟨i.1.1,i.1.2.1,j.1.2.1,
      ⟨i.determinant,j.determinant,k.determinant,l.determinant⟩,
      i.2.1,j.2.1,k.2.1,l.2.1⟩
  · rintro ⟨hx,hy,hz,⟨i,j,k,l⟩,p,r,s,t⟩
    exact ⟨edge q.abSum hx hy p i,edge q.bdSum hy hz r j,
      edge q.cdSum (Nat.add_pos_left hx _) hz s k,
      edge q.aeSum hx (Nat.add_pos_left hy _) t l⟩

end Chain
end
end Curvy.Companions
