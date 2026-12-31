module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

/-! # Explicit arithmetic certificates for the quadratic field of discriminant 229

The norm form uses the basis (1, ω), with ω² = ω + 57. The descent
below is independent of class field theory, prime enumeration and real
approximations. This module does not identify the abstract quadratic order
with a ring of integers or calculate a Mathlib class group.
-/

@[expose] public section
namespace Curvy.CubicClassGroup

def qnorm (a b : ℤ) : ℤ := a^2 + a*b - 57*b^2

theorem norm_neg (a b : ℤ) : qnorm (-a) (-b) = qnorm a b := by
  unfold qnorm
  ring

theorem norm_flip (a b : ℤ) : qnorm (-a-b) b = qnorm a b := by
  unfold qnorm
  ring

theorem norm_step (a b : ℤ) :
    qnorm (-8*a + 57*b) (a-7*b) = -qnorm a b := by
  unfold qnorm
  ring

theorem norm_relations :
    qnorm 7 1 = -1 ∧ qnorm 5 1 = -27 ∧ qnorm 6 1 = -15 := by decide

def SmallNorm (p a b : ℤ) : Prop := qnorm a b = p ∨ qnorm a b = -p

/-- The key strict estimates provide termination, without any floating point
    estimate for a square root. -/
theorem descent_bounds {p a b : ℤ} (hp : 0 < p) (hmax : p < 15)
    (hb : 0 < b) (hc : 0 ≤ 2*a+b) (h : SmallNorm p a b) :
    6*b < a ∧ a < 8*b := by
  have hb2 : 1 ≤ b^2 := by
    nlinarith [mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ b+1 by omega)]
  have hq : -14 ≤ qnorm a b ∧ qnorm a b ≤ 14 := by
    rcases h with he | he <;> omega
  have hid : (2*a+b)^2 = 229*b^2+4*qnorm a b := by
    unfold qnorm
    ring
  constructor
  · by_contra! ha
    have hn : 0 ≤ (13*b-(2*a+b))*(13*b+(2*a+b)) :=
      mul_nonneg (by omega) (by omega)
    nlinarith [hq.1]
  · by_contra! ha
    have hn : 0 ≤ ((2*a+b)-17*b)*((2*a+b)+17*b) :=
      mul_nonneg (by omega) (by omega)
    nlinarith [hq.2]

/-- Every nonzero represented absolute norm less than 15 is a square.
    This universal exclusion uses well-founded integer descent. -/
theorem small_norm_is_square {p : ℤ} (hp : 0 < p) (hmax : p < 15)
    (a b : ℤ) (h : SmallNorm p a b) : ∃ t : ℤ, t^2 = p := by
  have H (n : ℕ) : ∀ a : ℤ, SmallNorm p a (n : ℤ) → ∃ t : ℤ, t^2 = p := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a ha
      by_cases hn : n = 0
      · subst n
        rcases ha with he | he
        · exact ⟨a, by simpa [qnorm] using he⟩
        · have he' : a^2 = -p := by simpa [qnorm] using he
          have hn : 0 ≤ a^2 := sq_nonneg a
          omega
      · let A : ℤ := if 0 ≤ 2*a+(n : ℤ) then a else -a-(n : ℤ)
        have hA : qnorm A (n : ℤ) = qnorm a (n : ℤ) := by
          dsimp [A]
          split
          · rfl
          · exact norm_flip a _
        have hC : 0 ≤ 2*A+(n : ℤ) := by
          dsimp [A]
          split <;> omega
        have hs : SmallNorm p A (n : ℤ) := by
          unfold SmallNorm at ha ⊢
          rwa [hA]
        obtain ⟨hl,hu⟩ := descent_bounds hp hmax (by omega : 0 < (n : ℤ)) hC hs
        let x : ℤ := -8*A + 57*(n : ℤ)
        let y : ℤ := A - 7*(n : ℤ)
        have hxy : SmallNorm p x y := by
          unfold SmallNorm at hs ⊢
          dsimp [x,y]
          rw [norm_step]
          omega
        have hyl : -(n : ℤ) < y := by dsimp [y]; omega
        have hyu : y < (n : ℤ) := by dsimp [y]; omega
        by_cases hy : 0 ≤ y
        · have hc : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy
          have hlt : y.toNat < n := by omega
          exact ih y.toNat hlt x (by simpa only [hc] using hxy)
        · have hc : ((-y).toNat : ℤ) = -y := Int.toNat_of_nonneg (by omega)
          have hlt : (-y).toNat < n := by omega
          apply ih (-y).toNat hlt (-x)
          simpa only [SmallNorm, hc, norm_neg] using hxy
  by_cases hb : 0 ≤ b
  · have hc : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
    exact H b.toNat a (by simpa only [hc] using h)
  · have hc : ((-b).toNat : ℤ) = -b := Int.toNat_of_nonneg (by omega)
    apply H (-b).toNat (-a)
    simpa only [SmallNorm, hc, norm_neg] using h

private theorem three_five_not_square (p a : ℤ) (hp : p = 3 ∨ p = 5) :
    a^2 ≠ p := by
  intro h
  have hp5 : p ≤ 5 := by omega
  have hl : -2 ≤ a := by
    by_contra! hh
    have hm : 0 ≤ (a+3)*(a-3) :=
      mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    nlinarith
  have hu : a ≤ 2 := by
    by_contra! hh
    have hm : 0 ≤ (a+3)*(a-3) := mul_nonneg (by omega) (by omega)
    nlinarith
  interval_cases a <;> norm_num at h <;> omega

theorem norm_three_impossible (a b : ℤ) : ¬ SmallNorm 3 a b := by
  intro h
  obtain ⟨t,ht⟩ := small_norm_is_square (by decide) (by decide) a b h
  exact three_five_not_square 3 t (Or.inl rfl) ht

theorem norm_five_impossible (a b : ℤ) : ¬ SmallNorm 5 a b := by
  intro h
  obtain ⟨t,ht⟩ := small_norm_is_square (by decide) (by decide) a b h
  exact three_five_not_square 5 t (Or.inr rfl) ht


abbrev Order229 := QuadraticAlgebra ℤ 57 1

def coord (a b : ℤ) : Order229 := ⟨a,b⟩

theorem coord_norm (a b : ℤ) : (coord a b).norm = qnorm a b := by
  rw [QuadraticAlgebra.norm_def]
  change a*a + 1*a*b - 57*b*b = _
  unfold qnorm
  ring

def P (p r : ℤ) : Ideal Order229 := Ideal.span {coord p 0, coord (-r) 1}

private theorem span_four_principal
    (g0 g1 g2 g3 γ : Order229)
    (r0 r1 r2 r3 c0 c1 c2 c3 : Order229)
    (h0 : r0 * γ = g0) (h1 : r1 * γ = g1)
    (h2 : r2 * γ = g2) (h3 : r3 * γ = g3)
    (hr : γ = c0*g0 + c1*g1 + c2*g2 + c3*g3) :
    Ideal.span {g0,g1,g2,g3} = Ideal.span {γ} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Ideal.mem_span_singleton'.mpr ⟨r0,h0⟩
    · exact Ideal.mem_span_singleton'.mpr ⟨r1,h1⟩
    · exact Ideal.mem_span_singleton'.mpr ⟨r2,h2⟩
    · exact Ideal.mem_span_singleton'.mpr ⟨r3,h3⟩
  · rw [Ideal.span_singleton_le_iff_mem, hr]
    let J : Ideal Order229 := Ideal.span {g0,g1,g2,g3}
    have m0 : g0 ∈ J := Ideal.subset_span (by simp)
    have m1 : g1 ∈ J := Ideal.subset_span (by simp)
    have m2 : g2 ∈ J := Ideal.subset_span (by simp)
    have m3 : g3 ∈ J := Ideal.subset_span (by simp)
    exact J.add_mem (J.add_mem (J.add_mem
      (J.mul_mem_left _ m0) (J.mul_mem_left _ m1))
      (J.mul_mem_left _ m2)) (J.mul_mem_left _ m3)

private theorem span_pair_cube (x y : Order229) :
    (Ideal.span {x,y}) ^ 3 =
      Ideal.span {x*x*x, x*x*y, x*y*y, y*y*y} := by
  rw [pow_succ, pow_two, Ideal.span_pair_mul_span_pair, Ideal.span_mul_span]
  congr 1
  ext t
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl <;> simp [mul_comm,mul_left_comm]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨x*x,by simp,x,by simp,rfl⟩
    · exact ⟨x*x,by simp,y,by simp,rfl⟩
    · exact ⟨x*y,by simp,y,by simp,rfl⟩
    · exact ⟨y*y,by simp,y,by simp,rfl⟩

theorem cube_three : P 3 1 ^ 3 = Ideal.span {coord 5 1} := by
  rw [P, span_pair_cube]
  exact span_four_principal _ _ _ _ _
    (coord (-6) 1) (coord 21 (-2)) (coord (-45) 7) (coord 148 (-15))
    (coord (-118) 0) (coord 0 0) (coord 19 0) (coord 1 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem mixed_three_five : P 3 0 * P 5 4 = Ideal.span {coord 6 1} := by
  rw [P,P,Ideal.span_pair_mul_span_pair]
  exact span_four_principal _ _ _ _ _
    (coord (-7) 1) (coord 17 (-2)) (coord 19 (-2)) (coord (-38) 5)
    (coord 2 0) (coord 2 0) (coord (-1) 0) (coord 0 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem conjugate_three : P 3 0 * P 3 1 = Ideal.span {coord 3 0} := by
  rw [P,P,Ideal.span_pair_mul_span_pair]
  exact span_four_principal _ _ _ _ _
    (coord 3 0) (coord (-1) 1) (coord 0 1) (coord 19 0)
    (coord (-6) 0) (coord 0 0) (coord 0 0) (coord 1 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem conjugate_five : P 5 2 * P 5 4 = Ideal.span {coord 5 0} := by
  rw [P,P,Ideal.span_pair_mul_span_pair]
  exact span_four_principal _ _ _ _ _
    (coord 5 0) (coord (-4) 1) (coord (-2) 1) (coord 13 (-1))
    (coord 1 0) (coord 2 0) (coord (-2) 0) (coord 0 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Evaluation at the root 1 modulo 3 gives a proper ideal containing P(3,1). -/
def eval31 : Order229 →ₐ[ℤ] ZMod 3 :=
  QuadraticAlgebra.lift ⟨1, by decide⟩

theorem P31_proper : P 3 1 ≠ ⊤ := by
  have hle : P 3 1 ≤ RingHom.ker eval31.toRingHom := by
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> change eval31 _ = 0 <;> decide
  intro he
  have h1 : (1 : Order229) ∈ P 3 1 := by rw [he]; exact Submodule.mem_top
  have hzero := hle h1
  change eval31 1 = 0 at hzero
  rw [map_one] at hzero
  exact one_ne_zero hzero

/-- P(3,1) is not a principal ideal in the explicit quadratic order.
    If generated by γ, γ divides both 3 and ω−1, so its norm divides
    gcd(9,57)=3. The norm cannot be a unit or ±3. -/
theorem P31_nonprincipal : ¬ (P 3 1).IsPrincipal := by
  intro hp
  obtain ⟨γ,hγ⟩ := (Submodule.isPrincipal_iff (P 3 1)).mp hp
  change P 3 1 = Ideal.span {γ} at hγ
  have m1 : coord 3 0 ∈ P 3 1 := Ideal.subset_span (by simp)
  have m2 : coord (-1) 1 ∈ P 3 1 := Ideal.subset_span (by simp)
  rw [hγ, Ideal.mem_span_singleton'] at m1 m2
  obtain ⟨u,hu⟩ := m1
  obtain ⟨v,hv⟩ := m2
  have hu' : u.norm * γ.norm = 9 := by
    rw [← map_mul, hu]
    decide
  have hv' : v.norm * γ.norm = -57 := by
    rw [← map_mul, hv]
    decide
  have hd : γ.norm ∣ (3 : ℤ) := by
    refine ⟨-6*u.norm-v.norm, ?_⟩
    nlinarith
  have hd' : γ.norm.natAbs ∣ 3 := Int.natAbs_dvd_natAbs.mpr hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd' with h | h
  · have hunit : IsUnit γ.norm := Int.isUnit_iff_natAbs_eq.mpr h
    exact P31_proper (hγ.trans (Ideal.span_singleton_eq_top.mpr
      (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr hunit)))
  · have hsign : γ.norm = 3 ∨ γ.norm = -3 := by
      rcases Int.natAbs_eq γ.norm with he | he <;> omega
    have hq : γ.norm = qnorm γ.re γ.im := coord_norm γ.re γ.im
    exact norm_three_impossible γ.re γ.im (by unfold SmallNorm; rwa [← hq])

/-- The four local types of the rational prime in the cubic example. -/
inductive LocalType where
  | split | transposition | threeCycle | ramified
  deriving DecidableEq, Repr

namespace LocalType
variable {R : Type*} [CommRing R]

def artin (t : LocalType) (X : R) : R := match t with
  | .split => (1-X)^2
  | .transposition => 1-X^2
  | .threeCycle => 1+X+X^2
  | .ramified => 1-X

def cubic (t : LocalType) (X : R) : R := match t with
  | .split => (1-X)^3
  | .transposition => (1-X)*(1-X^2)
  | .threeCycle => 1-X^3
  | .ramified => (1-X)^2

def quadratic (t : LocalType) (X : R) : R := match t with
  | .split => (1-X)^2
  | .transposition => 1-X^2
  | .threeCycle => (1-X)^2
  | .ramified => 1-X

def regular (t : LocalType) (X : R) : R := match t with
  | .split => (1-X)^6
  | .transposition => (1-X^2)^3
  | .threeCycle => (1-X^3)^2
  | .ramified => (1-X)^3

theorem cubic_factor (t : LocalType) (X : R) :
    t.cubic X = (1-X)*t.artin X := by
  cases t <;> simp [cubic,artin] <;> ring

theorem regular_factor (t : LocalType) (X : R) :
    t.regular X * (1-X)^2 = t.quadratic X * (t.cubic X)^2 := by
  cases t <;> simp [regular,quadratic,cubic] <;> ring

end LocalType
end Curvy.CubicClassGroup
