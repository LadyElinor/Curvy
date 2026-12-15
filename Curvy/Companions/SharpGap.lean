module

public import Curvy.Companions.Distinct
public import Mathlib.Data.Nat.Squarefree

/-! # Equality in the six-label lower bound

For each member of the dyadic family the lower bound is attained exactly
when both intermediate labels are squarefree. No assumption on the square
root of the total is required.
-/

@[expose] public section
namespace Curvy.Companions.Distinct
open ThreeSites
noncomputable section

private lemma clean {m : ℕ} (hm : 0 < m) : layer m = 1 ↔ Squarefree m := by
  constructor
  · intro he
    have h : radical m = m := by simpa only [he, mul_one] using layer_factor m
    exact h ▸ (show Squarefree (radical m) from Nat.squarefree_prod_primeFactors m)
  · intro h
    rw [layer, radical, Nat.prod_primeFactors_of_squarefree h, Nat.div_self hm]

private lemma equality_forces (n : ℕ) (he : (chain n).gap = ((scale n:ℝ)+2)/4) :
    layer (scale n^2+1) = 1 ∧ layer (1+2*scale n) = 1 := by
  obtain ⟨m,x,y,z,hm,_,_,_,hr,hu,_,hs⟩ := (chain n).gap_isLeast.1
  have ha := hr.reuse_iff.mp hu
  obtain ⟨h,j,hh,hj,u,v,hd⟩ := restrictions hm ha hr.balance
  have low := Nat.le_of_dvd (by omega : 0 < h+2*j) hd
  rw [scaled_span hr u v, he] at hs
  have sum : 2*(h+j) = scale n + 2 := by
    exact_mod_cast (show 2*((h:ℝ)+j) = (scale n:ℝ)+2 by linarith only [hs])
  have h1 : h = 1 := by omega
  have h2 : 2*j = scale n := by omega
  obtain ⟨hc,he',_,_⟩ := ha
  rw [layers] at hc he'
  change layer (scale n ^ 2) * layer 1 * layer (scale n^2+1) ∣ m.u at hc
  change layer 1 * layer (2*scale n) * layer (1+2*scale n) ∣ m.v at he'
  have ht := scale_pos n
  have hu' : m.u = layer (scale n ^ 2) := by
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    rw [u,h1,mul_one,first_layer]
  rw [unit_layer, mul_one, hu'] at hc
  have hc1 : layer (scale n^2+1) ∣ 1 :=
    (Nat.mul_dvd_mul_iff_left (layer_pos (pow_pos ht 2))).mp (by rw [mul_one]; exact hc)
  rw [unit_layer,one_mul,last_layer,v,Nat.mul_dvd_mul_iff_left ht] at he'
  have hd' : layer (1+2*scale n) ∣ 2*scale n :=
    dvd_mul_of_dvd_right (h2 ▸ (dvd_mul_of_dvd_right he' 2)) _
  exact ⟨Nat.eq_one_of_dvd_one hc1, Nat.eq_one_of_dvd_one
    ((Nat.dvd_add_left hd').mp (layer_dvd _))⟩

private lemma equality_witness (n : ℕ) (hc : layer (scale n^2+1) = 1)
    (he : layer (1+2*scale n) = 1) :
    ((scale n : ℝ)+2)/4 ∈ (chain n).gaps := by
  let t := scale n
  let A := layer (t^2)
  let f := t^2+1+2*t
  have ht : 0 < t := scale_pos n
  have hA : 0 < A := layer_pos (pow_pos ht 2)
  have hf : 0 < f := by unfold f; positivity
  have hhalf : 2 * A = t^2 := first_layer n
  have ht2 : 2 ∣ t := dvd_pow_self _ (by omega : n+2 ≠ 0)
  obtain ⟨j,hj⟩ := ht2
  have ha : A = t*j := by
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    rw [hhalf,sq,← mul_left_comm t 2,← hj]
  have hdiv : t ∣ A := ⟨j,ha⟩
  let m : Profile := ⟨A,A,f*A,f*A⟩
  have hm : m.positive := ⟨hA,hA,Nat.mul_pos hf hA,Nat.mul_pos hf hA⟩
  have bal : (chain n).balanced m := by
    change 1*(f*A) = 2*t*A + (t^2+1)*A ∧ 1*(f*A) = (1+2*t)*A + t^2*A
    unfold f
    constructor <;> ring
  have parity : m.sameParity := by
    have ev : 2 ∣ A := dvd_trans ⟨j,hj⟩ hdiv
    have ev' := dvd_mul_of_dvd_right ev f
    change A%2 = A%2 ∧ A%2 = (f*A)%2 ∧ (f*A)%2 = (f*A)%2
    omega
  have ad : (chain n).admissible m := by
    rw [Chain.admissible, layers, layers, layers, layers]
    change A * layer 1 * layer (t^2+1) ∣ A ∧
      layer 1 * layer (2*t) * layer (1+2*t) ∣ A ∧
      layer (t^2+1) * layer (2*t) * layer f ∣ f*A ∧
      A * layer (1+2*t) * layer (t^2+(1+2*t)) ∣ f*A
    rw [unit_layer,hc,he,last_layer,← add_assoc]
    simp only [mul_one,one_mul]
    rw [mul_comm f A]
    exact ⟨dvd_refl _,hdiv,Nat.mul_dvd_mul hdiv (layer_dvd _),
      Nat.mul_dvd_mul (dvd_refl _) (layer_dvd _)⟩
  obtain ⟨x,y,z,hx,hy,hz,hr,hu,hp⟩ := (Chain.primitive_spectrum hm).mpr ⟨bal,ad,parity⟩
  refine ⟨m,x,y,z,hm,hx,hy,hz,hr,hu,hp,?_⟩
  rw [scaled_span (h := 1) (j := j) hr (by rw [mul_one]; exact hhalf) ha]
  have hreal : (scale n:ℝ) = 2*j := by exact_mod_cast hj
  rw [hreal]
  norm_num
  ring

theorem equality_iff (n : ℕ) :
    (chain n).gap = ((scale n:ℝ)+2)/4 ↔
      Squarefree (scale n^2+1) ∧ Squarefree (1+2*scale n) := by
  rw [← clean (by omega : 0 < scale n^2+1), ← clean (by omega : 0 < 1+2*scale n)]
  exact ⟨equality_forces n, fun ⟨hc,he⟩ =>
    le_antisymm ((chain n).gap_isLeast.2 (equality_witness n hc he)) (minimum_bound n)⟩

end
end Curvy.Companions.Distinct
