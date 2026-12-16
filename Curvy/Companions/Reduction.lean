module

public import Curvy.Companions.Gluing
public import Mathlib.Data.Nat.Squarefree

/-! # One congruence controls the two outer divisibilities

Write n as radical(n) times layer(n). Cancelling the common factors
turns both outer integrality tests into congruences modulo
radical(b) times layer(a+b+d). Their coefficient determinant is -b(a+b+d).
-/

@[expose] public section
namespace Curvy.Companions
open ThreeSites
noncomputable section

def layer (n : ℕ) := n / radical n

lemma layer_factor (n : ℕ) : radical n * layer n = n :=
  Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd n)

lemma layer_eq_one {m : ℕ} (hm : 0 < m) : layer m = 1 ↔ Squarefree m := by
  constructor
  · intro he
    have h : radical m = m := by simpa only [he, mul_one] using layer_factor m
    exact h ▸ (show Squarefree (radical m) from Nat.squarefree_prod_primeFactors m)
  · intro h
    rw [layer, radical, Nat.prod_primeFactors_of_squarefree h, Nat.div_self hm]

lemma layer_pos {n : ℕ} (hn : 0 < n) : 0 < layer n := by
  have h := layer_factor n
  by_contra! he
  rw [show layer n = 0 by omega,mul_zero] at h
  omega

lemma radical_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) :
    radical (a*b) = radical a * radical b := by
  unfold radical
  rw [Nat.primeFactors_mul ha.ne' hb.ne',Finset.prod_union h.disjoint_primeFactors]

lemma layer_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) :
    layer (a*b) = layer a * layer b := by
  have hr : 0 < radical (a*b) :=
    Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _) (Nat.mul_pos ha hb)
  apply Nat.mul_left_cancel hr
  rw [layer_factor,radical_mul ha hb h,mul_mul_mul_comm,layer_factor,layer_factor]

lemma layers (u : Triple) : u.M = layer u.a * layer u.b * layer u.c := by
  change layer (u.a*u.b*u.c) = _
  rw [layer_mul (Nat.mul_pos u.ha u.hb) u.hc (u.cop_ac.mul_left u.cop_bc),
    layer_mul u.ha u.hb u.cop]

lemma layer_dvd (n : ℕ) : layer n ∣ n := Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd _)

namespace Chain
variable (q : Chain)

def leftNum (u v : ℕ) := q.d*u + (q.a+q.b)*v
def rightNum (u v : ℕ) := (q.b+q.d)*u + q.a*v

def modulus := radical q.b * layer (q.a+q.b+q.d)
def α := layer q.a * radical q.d
def β := radical (q.a+q.b) * layer (q.b+q.d)
def γ := layer (q.a+q.b) * radical (q.b+q.d)
def δ := radical q.a * layer q.d

theorem modulus_pos : 0 < q.modulus :=
  Nat.mul_pos (Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _) q.hb)
    (layer_pos (Nat.add_pos_right _ q.hd))

theorem modulus_dvd : q.modulus ∣ q.b*(q.a+q.b+q.d) :=
  Nat.mul_dvd_mul (Nat.prod_primeFactors_dvd _) (layer_dvd _)

lemma coefficients :
    q.α*q.δ + q.b*(q.a+q.b+q.d) = q.β*q.γ := by
  have l : q.α*q.δ = q.a*q.d := by
    unfold α δ
    rw [mul_mul_mul_comm,mul_comm (layer q.a),layer_factor,layer_factor]
  have r : q.β*q.γ = (q.a+q.b)*(q.b+q.d) := by
    unfold β γ
    rw [mul_mul_mul_comm,mul_comm (layer (q.b+q.d)),layer_factor,layer_factor]
  rw [l,r]
  ring

private lemma pairs :
    (q.b*(q.a+q.b+q.d)).Coprime (q.a*q.d) ∧
    (q.b*(q.a+q.b+q.d)).Coprime ((q.a+q.b)*(q.b+q.d)) := by
  have hf : Nat.Coprime (q.a+q.b+q.d) q.a ∧ Nat.Coprime (q.a+q.b+q.d) (q.b+q.d) := by
    rw [add_assoc]
    exact ⟨q.aeSum.cop_ac.symm,q.aeSum.cop_bc.symm⟩
  exact ⟨(q.ab.symm.mul_right q.bd).mul_left (hf.1.mul_right q.cdSum.cop_bc.symm),
    (q.abSum.cop_bc.mul_right q.bdSum.cop_ac).mul_left (q.cdSum.cop_ac.symm.mul_right hf.2)⟩

theorem units : q.modulus.Coprime q.α ∧ q.modulus.Coprime q.β ∧
    q.modulus.Coprime q.γ ∧ q.modulus.Coprime q.δ := by
  have h := Nat.Coprime.of_dvd_left q.modulus_dvd q.pairs.1
  have g := Nat.Coprime.of_dvd_left q.modulus_dvd q.pairs.2
  exact ⟨h.of_dvd_right (Nat.mul_dvd_mul (layer_dvd _) (Nat.prod_primeFactors_dvd _)),
    g.of_dvd_right (Nat.mul_dvd_mul (Nat.prod_primeFactors_dvd _) (layer_dvd _)),
    g.of_dvd_right (Nat.mul_dvd_mul (layer_dvd _) (Nat.prod_primeFactors_dvd _)),
    h.of_dvd_right (Nat.mul_dvd_mul (Nat.prod_primeFactors_dvd _) (layer_dvd _))⟩

theorem equivalent_rows (k l : ℕ) :
    q.modulus ∣ q.α*k+q.β*l ↔ q.modulus ∣ q.γ*k+q.δ*l := by
  have eq : q.δ*(q.α*k+q.β*l) + q.b*(q.a+q.b+q.d)*k = q.β*(q.γ*k+q.δ*l) := by
    linarith only [congrArg (fun n => n*k) q.coefficients]
  have hd := dvd_mul_of_dvd_left q.modulus_dvd k
  constructor
  · intro h
    apply q.units.2.1.dvd_of_dvd_mul_left
    rw [← eq]
    exact dvd_add (dvd_mul_of_dvd_right h _) hd
  · intro h
    apply q.units.2.2.2.dvd_of_dvd_mul_left
    rw [← Nat.dvd_add_left hd,eq]
    exact dvd_mul_of_dvd_right h _

lemma left_reduced (k l : ℕ) :
    q.b*q.minima.w ∣ q.leftNum (k*q.minima.u) (l*q.minima.v) ↔
      q.modulus ∣ q.α*k + q.β*l := by
  let g := layer q.b * layer (q.a+q.b) * layer q.d
  have hg : 0 < g := Nat.mul_pos (Nat.mul_pos (layer_pos q.hb) (layer_pos q.abSum.hc))
    (layer_pos q.hd)
  have den : q.b*q.minima.w = g*q.modulus := by
    change q.b*q.cdSum.M = _
    rw [layers]
    unfold cdSum g modulus
    simp only
    calc
      _ = radical q.b * layer q.b * (layer (q.a+q.b) * layer q.d * layer (q.a+q.b+q.d)) :=
        by rw [layer_factor]
      _ = _ := by ring
  have num : q.leftNum (k*q.minima.u) (l*q.minima.v) = g*(q.α*k+q.β*l) := by
    change q.leftNum (k*q.abSum.M) (l*q.bdSum.M) = _
    rw [layers,layers]
    unfold leftNum abSum bdSum g α β
    simp only
    linarith only [congrArg (fun n => k*layer q.a*layer q.b*layer (q.a+q.b)*n) (layer_factor q.d),
      congrArg (fun n => l*layer q.b*layer q.d*layer (q.b+q.d)*n) (layer_factor (q.a+q.b))]
  rw [den,num,Nat.mul_dvd_mul_iff_left hg]

lemma right_reduced (k l : ℕ) :
    q.b*q.minima.t ∣ q.rightNum (k*q.minima.u) (l*q.minima.v) ↔
      q.modulus ∣ q.γ*k + q.δ*l := by
  let g := layer q.a * layer q.b * layer (q.b+q.d)
  have hg : 0 < g := Nat.mul_pos (Nat.mul_pos (layer_pos q.ha) (layer_pos q.hb))
    (layer_pos q.bdSum.hc)
  have den : q.b*q.minima.t = g*q.modulus := by
    change q.b*q.aeSum.M = _
    rw [layers]
    unfold aeSum g modulus
    simp only
    rw [← add_assoc]
    calc
      _ = radical q.b * layer q.b * (layer q.a * layer (q.b+q.d) * layer (q.a+q.b+q.d)) :=
        by rw [layer_factor]
      _ = _ := by ring
  have num : q.rightNum (k*q.minima.u) (l*q.minima.v) = g*(q.γ*k+q.δ*l) := by
    change q.rightNum (k*q.abSum.M) (l*q.bdSum.M) = _
    rw [layers,layers]
    unfold rightNum abSum bdSum g γ δ
    simp only
    linarith only [congrArg (fun n => k*layer q.a*layer q.b*layer (q.a+q.b)*n)
      (layer_factor (q.b+q.d)),
      congrArg (fun n => l*layer q.b*layer q.d*layer (q.b+q.d)*n) (layer_factor q.a)]
  rw [den,num,Nat.mul_dvd_mul_iff_left hg]

theorem reduction (k l : ℕ) :
    (q.b*q.minima.w ∣ q.leftNum (k*q.minima.u) (l*q.minima.v) ∧
     q.b*q.minima.t ∣ q.rightNum (k*q.minima.u) (l*q.minima.v)) ↔
      q.modulus ∣ q.α*k+q.β*l := by
  rw [q.left_reduced,q.right_reduced,← q.equivalent_rows,and_self]

end Chain
end
end Curvy.Companions
