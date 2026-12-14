module

public import Curvy.Companions.Reuse
public import Curvy.Companions.Sieve
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Primitive representatives at the exact determinant
All orientations are positive. We translate along the primitive reference
vector, preserving the determinant and the normalized separation.
-/

@[expose] public section
open Curvy.CompanionSieve
namespace Curvy.ThreeSites.Triple
noncomputable section
variable (t : Triple)

theorem translated {x y m : ℕ} (he : t.a*y = t.b*x + m) (j : ℕ) :
    t.a*(y+j*t.b) = t.b*(x+j*t.a) + m := by
  rw [mul_add, he]
  ring

/-- In a unimodular basis, the common divisors of the translated pair
are exactly those of the fixed determinant and a translated scalar. -/
lemma common_iff {X Y m u v w r : ℕ} (he : t.a*Y = t.b*X + m)
    (hv : t.a*v = t.b*u + 1) (hw : v*X + m*r = w + u*Y) (d : ℕ) :
    (d ∣ X ∧ d ∣ Y) ↔ (d ∣ w ∧ d ∣ m) := by
  constructor
  · rintro ⟨dx,dy⟩
    have dm : d ∣ m := by
      rw [← Nat.dvd_add_right (dvd_mul_of_dvd_right dx t.b), ← he]
      exact dvd_mul_of_dvd_right dy _
    refine ⟨?_,dm⟩
    rw [← Nat.dvd_add_left (dvd_mul_of_dvd_right dy u), ← hw]
    exact dvd_add (dvd_mul_of_dvd_right dx _) (dvd_mul_of_dvd_left dm _)
  · rintro ⟨dw,dm⟩
    have ex : X + t.a*(m*r) = t.a*w + u*m := by
      have e := congrArg (fun n => t.a*n) hw
      linarith only [e, congrArg (fun n => n*X) hv, congrArg (fun n => u*n) he]
    have ey : Y + t.b*(m*r) = t.b*w + v*m := by
      have e := congrArg (fun n => t.b*n) hw
      linarith only [e, congrArg (fun n => n*Y) hv, congrArg (fun n => v*n) he]
    constructor
    · rw [← Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dm r) t.a), ex]
      exact dvd_add (dvd_mul_of_dvd_right dw _) (dvd_mul_of_dvd_right dm _)
    · rw [← Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dm r) t.b), ey]
      exact dvd_add (dvd_mul_of_dvd_right dw _) (dvd_mul_of_dvd_right dm _)

theorem scalar_shift {x y m : ℕ} (hx : 0 < x) (hm : 0 < m) (he : t.a*y = t.b*x + m) :
    ∃ s : ℕ, 0 < s ∧ ∀ j : ℕ, Nat.gcd (x+j*t.a) (y+j*t.b) = Nat.gcd (s+j) m := by
  obtain ⟨u,v,_,_,hv,huv⟩ := t.represent 1 (by decide)
  let s := v*x + (m-1)*(u*y)
  have hs : 0 < s := Nat.add_pos_left (Nat.mul_pos hv hx) _
  refine ⟨s,hs,fun j => ?_⟩
  have hh : v*(x+j*t.a) + m*(u*y) = s+j+u*(y+j*t.b) := by
    have de : m*(u*y) = (m-1)*(u*y) + u*y := by
      rw [← Nat.succ_mul, show (m-1).succ = m by omega]
    rw [de]
    unfold s
    linarith only [congrArg (fun n => n*j) huv]
  have eq (d : ℕ) := t.common_iff (t.translated he j) huv hh d
  exact Nat.dvd_antisymm
    (dvd_gcd ((eq _).mp ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩).1
      ((eq _).mp ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩).2)
    (dvd_gcd ((eq _).mpr ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩).1
      ((eq _).mpr ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩).2)

theorem primitive_shift {x y m : ℕ} (hx : 0 < x) (hm : 0 < m) (he : t.a*y = t.b*x + m) :
    ∃ j : ℕ, j < CompanionSieve.length m ∧ Nat.Coprime (x+j*t.a) (y+j*t.b) := by
  obtain ⟨s,hs,eq⟩ := t.scalar_shift hx hm he
  obtain ⟨k,hk,hL,hc⟩ := short_interval hm (s-1)
  refine ⟨k-1,by omega,?_⟩
  rw [Nat.coprime_iff_gcd_eq_one,eq, show s+(k-1) = s-1+k by omega]
  exact hc.gcd_eq_one

/-- Every admissible positive determinant occurs with a primitive pair.
The search for its primitive representative only uses primes of m. -/
theorem primitive_spectrum {m : ℕ} (hm : 0 < m) (hd : t.M ∣ m) :
    ∃ x y : ℕ, t.transversal x y ∧ Nat.Coprime x y ∧
      x ≤ t.a * CompanionSieve.length m ∧ t.a*y = t.b*x + m := by
  obtain ⟨x,y,hx,hxa,hy,_,he⟩ := (t.spectrum m hm).mpr hd
  obtain ⟨j,hj,hc⟩ := t.primitive_shift hx hm he
  have e := t.translated he j
  refine ⟨_,_,⟨Nat.add_pos_left hx _,Nat.add_pos_left hy _,(t.determinant_iff e).mpr hd,
    ?_⟩,hc,?_,e⟩
  · rw [e]; omega
  · calc
      _ ≤ t.a + j*t.a := Nat.add_le_add_right hxa _
      _ = t.a*(j+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hj

theorem primitive_minimum :
    IsLeast {g : ℝ | ∃ x y : ℕ, t.transversal x y ∧ Nat.Coprime x y ∧ t.gap x y = g}
      t.step := by
  obtain ⟨x,y,h,hc,_,e⟩ := t.primitive_spectrum t.M_pos (dvd_refl _)
  refine ⟨⟨x,y,h,hc,?_⟩,?_⟩
  · rw [t.gap_formula e,t.step_eq]
  · rintro _ ⟨u,v,hu,_,rfl⟩
    exact t.unavoidable hu


open Finset

/-- The cost of finding a primitive representative is smaller than every
fixed positive power of D, up to a uniform constant depending on the exponent. -/
theorem shift_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Triple, (CompanionSieve.length u.M:ℝ) ≤ C * (u.D:ℝ)^ε := by
  obtain ⟨B,hB⟩ := exists_nat_gt ((4:ℝ)^ε⁻¹)
  refine ⟨(4:ℝ)^B,by positivity,fun u => ?_⟩
  let s := u.N.primeFactors
  have div : u.M ∣ u.N := ⟨u.D, by rw [mul_comm,u.factor]⟩
  have hsub : u.M.primeFactors ⊆ s := Nat.primeFactors_mono div u.hN.ne'
  have small : (s.filter (· < B)).card ≤ B := by
    apply le_trans (b := (range B).card) _ (by simp)
    exact card_le_card fun i h => mem_range.mpr (mem_filter.mp h).2
  have loc (p : ℕ) (hp : p ∈ s) :
      (4:ℝ) ≤ (if p < B then (4:ℝ) else 1) * (p:ℝ)^ε := by
    split
    · exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) hε.le)
    · rw [one_mul]
      have hb : (4:ℝ)^ε⁻¹ ≤ (p:ℝ) :=
        hB.le.trans (by exact_mod_cast (show B ≤ p by omega))
      exact (Real.rpow_inv_le_iff_of_pos (by norm_num) (by positivity) hε).mp hb
  calc
    _ ≤ (4:ℝ)^s.card := by
      unfold CompanionSieve.length
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (card_le_card hsub)
    _ = ∏ _p ∈ s, (4:ℝ) := by rw [prod_const]
    _ ≤ ∏ p ∈ s, (if p < B then (4:ℝ) else 1) * (p:ℝ)^ε :=
      prod_le_prod₀ (by intros;norm_num) loc
    _ = (4:ℝ)^(s.filter (· < B)).card * (u.D:ℝ)^ε := by
      rw [prod_mul_distrib, ← prod_filter (· < B) (fun _ => (4:ℝ)), prod_const,
        Real.finsetProd_rpow _ (fun p : ℕ => (p:ℝ)) (by intros; positivity)]
      simp only [D, radical, Nat.cast_prod, s]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) small) (by positivity)

/-- A primitive minimizer exists with controlled first coordinate.
The second coordinate differs by the exact step c/D. -/
theorem primitive_control (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Triple, ∃ x y : ℕ, u.transversal x y ∧ Nat.Coprime x y ∧
      (x:ℝ)/u.a ≤ C*(u.D:ℝ)^ε ∧ u.gap x y = u.step := by
  obtain ⟨C,hC,h⟩ := shift_bound ε hε
  refine ⟨C,hC,fun u => ?_⟩
  obtain ⟨x,y,ht,hp,hx,he⟩ := u.primitive_spectrum u.M_pos (dvd_refl _)
  refine ⟨x,y,ht,hp,?_,by rw [u.gap_formula he,u.step_eq]⟩
  apply le_trans _ (h u)
  rw [div_le_iff₀ (by exact_mod_cast u.ha : (0:ℝ) < u.a), mul_comm]
  exact_mod_cast hx

/-- Precise remaining obstacle at each positive exponent. A primitive pair
at the first determinant with bounded second coordinate is equivalent to abc. -/
theorem primitive_iff (ε : ℝ) (hε : 0 < ε) :
    (∃ C : ℝ, 0 < C ∧ ∀ u : Triple, (u.c:ℝ) ≤ C*(u.D:ℝ)^(1+ε)) ↔
    (∃ B : ℝ, 0 < B ∧ ∀ u : Triple, ∃ x y : ℕ, u.transversal x y ∧ Nat.Coprime x y ∧
      u.gap x y = u.step ∧ (y:ℝ)/u.b ≤ B*(u.D:ℝ)^ε) := by
  constructor
  · rintro ⟨C,hC,h⟩
    obtain ⟨K,hK,hk⟩ := primitive_control ε hε
    refine ⟨C+K,by positivity,fun u => ?_⟩
    obtain ⟨x,y,ht,hp,hx,hg⟩ := hk u
    refine ⟨x,y,ht,hp,hg,?_⟩
    have he := (u.scale_iff ε C).mp (h u)
    unfold gap at hg
    linarith only [hg,hx,he]
  · rintro ⟨B,hB,h⟩
    refine ⟨B,hB,fun u => (u.scale_iff ε B).mpr ?_⟩
    obtain ⟨x,y,_,_,hg,hy⟩ := h u
    rw [← hg,gap]
    exact (sub_le_self _ (by positivity)).trans hy

end
end Curvy.ThreeSites.Triple


namespace Curvy.CompanionControl

/-- For 4 + 5 = 9, rad(180) = 30, so the first determinant is 6.
The first three positive representatives are all nonprimitive. -/
theorem first_primitive :
    (∀ x y : ℕ, 0 < x → 4*y = 5*x+6 → Nat.Coprime x y → 14 ≤ x) ∧
    (4*19 = 5*14+6 ∧ Nat.Coprime 14 19) := by
  refine ⟨?_,by decide⟩
  intro x y hx he hc
  by_contra! h
  have poss : (x = 2 ∧ y = 4) ∨ (x = 6 ∧ y = 9) ∨ (x = 10 ∧ y = 14) := by omega
  rcases poss with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> revert hc <;> decide

end Curvy.CompanionControl
