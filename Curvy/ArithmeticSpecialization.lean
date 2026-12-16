module

public import Curvy.ReversibleQuotient
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Algebra.Field.Rat

/-! # Two observation bases at the dyadic packet

The first theorem propagates a finite test at an injective character to
every odd kernel size. The second calculation keeps the value at 3 in the
base and detects invariant germs by the orders of normalized radical values.
The topological hypotheses are proved separately for the arithmetic space.
-/

@[expose] public section

namespace Curvy.ArithmeticSpecialization

/-- A finite collection of tests gives an odd modulus M. For all sufficiently
deep j the value is known whenever the odd kernel size d is coprime to M.
Invariance for each prime has its own cutoff. Only finitely many are needed. -/
theorem propagate_odd (f : ℕ → ℕ → ℚ) (c : ℚ) (M N : ℕ) (hM : 0 < M)
    (clean : ∀ j ≥ N, ∀ d, 0 < d → ¬ 2 ∣ d → d.Coprime M → f j d = c)
    (step : ∀ p : ℕ, ∃ K : ℕ, ∀ j ≥ K, p.Prime → ¬ 2 ∣ p →
      ∀ d, 0 < d → ¬ 2 ∣ d → f j (p*d) = f j d) :
    ∃ K, ∀ j ≥ K, ∀ d, 0 < d → ¬ 2 ∣ d → f j d = c := by
  choose k hk using step
  refine ⟨max N ((Finset.range (M+1)).sup k), ?_⟩
  intro j hj d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd ho
    by_cases hc : d.Coprime M
    · exact clean j ((le_max_left _ _).trans hj) d hd ho hc
    have bad : ∃ p, Nat.Prime p ∧ p ∣ d ∧ p ∣ M := by
      by_contra h
      exact hc (Nat.coprime_of_dvd' (fun p hp hpd hpm => (h ⟨p, hp, hpd, hpm⟩).elim))
    obtain ⟨p, hp, hpd, hpm⟩ := bad
    have hpj : k p ≤ j := le_trans
      (Finset.le_sup (f := k) (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hM hpm))))
      ((le_max_right _ _).trans hj)
    have hpo : ¬ 2 ∣ p := fun h => ho (h.trans hpd)
    have hd' : 0 < d / p := Nat.div_pos (Nat.le_of_dvd hd hpd) hp.pos
    have ho' : ¬ 2 ∣ d / p := fun h => ho (h.trans (Nat.div_dvd_of_dvd hpd))
    have he := hk p j hpj hp hpo (d / p) hd' ho'
    rw [Nat.mul_div_cancel' hpd] at he
    exact he.trans (ih (d / p) (Nat.div_lt_self hd hp.one_lt) hd' ho')

variable {G : Type*} [Monoid G]

/-- Normalized radical values form a compatible tower. A return 3^a u
looks a levels deeper and then raises the old phase to the power u. -/
theorem phase_transition (w : ℕ → G) (hw : ∀ j, w (j+1) ^ 3 = w j)
    (h a u : ℕ) :
    w (h+a) ^ (3^a * u) = w h ^ u := by
  have tower (k : ℕ) : w (h+k) ^ (3^k) = w h := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, pow_succ', pow_mul, hw, ih]
  rw [pow_mul, tower]

theorem phase_order (w : ℕ → G) (hw : ∀ j, w (j+1) ^ 3 = w j) (w0 : w 0 = 1)
    (h a u : ℕ) (hu : ¬ 3 ∣ u) :
    orderOf (w (h+a) ^ (3^a * u)) = orderOf (w h) := by
  have hd : orderOf (w h) ∣ 3 ^ h := by
    rw [orderOf_dvd_iff_pow_eq_one]
    simpa [w0] using phase_transition w hw 0 h 1
  rw [phase_transition w hw]
  exact ((Nat.Coprime.pow_left h (Nat.prime_three.coprime_iff_not_dvd.mpr hu)).of_dvd_left hd).orderOf_pow

/-- A kernel size 3^h d with d prime to 3 gains exactly a powers of 3. -/
theorem kernel_height (h d a u : ℕ) (hd : ¬ 3 ∣ d) (hu : ¬ 3 ∣ u) :
    (3^h*d)*(3^a*u) = 3^(h+a)*(d*u) ∧ ¬ 3 ∣ d*u := by
  rw [pow_add, Nat.prime_three.dvd_mul]
  exact ⟨by ac_rfl, not_or.mpr ⟨hd, hu⟩⟩

open Filter

variable {X : Type*} (L : Filter X) (ord : X → ℕ)

/-- Indicator of phase order 3^(i+1). At a central point all these vanish. -/
def sector (i : ℕ) (x : X) : ℚ := if ord x = 3^(i+1) then 1 else 0

theorem sector_central (i : ℕ) (x : X) (hx : ord x = 1) : sector ord i x = 0 := by
  have hg : 1 < 3^(i+1) := one_lt_pow₀ (by decide : 1 < (3 : ℕ)) (by omega)
  simp [sector, hx, hg.ne]

def germMap : (X → ℚ) →ₗ[ℚ] Germ L ℚ where
  toFun f := (f : Germ L ℚ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Equality of the order on a sufficiently small neighborhood suffices. -/
theorem sector_fixed (D : X → X) (hd : Tendsto D L L)
    (ho : ∀ᶠ x in L, ord (D x) = ord x) (i : ℕ) :
    (germMap L (sector ord i)).compTendsto D hd = germMap L (sector ord i) := by
  apply (Germ.coe_eq (l := L) (f := sector ord i ∘ D) (g := sector ord i)).mpr
  filter_upwards [ho] with x hx
  simp [sector, hx]

/-- The realization hypothesis asks for each order in every neighborhood.
It does not require one point realizing all orders simultaneously. -/
theorem sector_independent
    (seen : ∀ i : ℕ, ∀ U ∈ L, ∃ x ∈ U, ord x = 3^(i+1)) :
    LinearIndependent ℚ (fun i => germMap L (sector ord i)) := by
  apply linearIndependent_iff'.mpr
  intro s a he i hi
  have hz : germMap L (∑ k ∈ s, a k • sector ord k) = germMap L 0 := by
    simpa only [map_sum, map_smul, map_zero] using he
  have heq : (∑ k ∈ s, a k • sector ord k) =ᶠ[L] (0 : X → ℚ) :=
    Germ.coe_eq.mp hz
  obtain ⟨x, hx, hxi⟩ := seen i _ heq
  have test (k : ℕ) : sector ord k x = if k = i then 1 else 0 := by
    have hh : ord x = 3^(k+1) ↔ k = i := by
      rw [hxi, (Nat.pow_right_injective (by decide : 2 ≤ 3)).eq_iff]
      omega
    simp only [sector, hh]
  change (∑ k ∈ s, a k • sector ord k) x = 0 at hx
  simpa [Finset.sum_apply, Pi.smul_apply, test, mul_ite, hi] using hx

/-- In particular, passing to the quotient by forward transients cannot
remove any of the sector tests. The operator is pullback on ordinary germs. -/
theorem sectors_survive (D : X → X) (hd : Tendsto D L L)
    (ho : ∀ᶠ x in L, ord (D x) = ord x)
    (F : Module.End ℚ (Germ L ℚ)) (hf : ∀ g, F g = g.compTendsto D hd)
    (seen : ∀ i : ℕ, ∀ U ∈ L, ∃ x ∈ U, ord x = 3^(i+1)) :
    LinearIndependent ℚ (fun i =>
      (ReversibleQuotient.transient F).mkQ (germMap L (sector ord i))) := by
  let e := fun i => germMap L (sector ord i)
  have fixed (i : ℕ) : F (e i) = e i := (hf _).trans (sector_fixed L ord D hd ho i)
  apply linearIndependent_iff'.2
  intro s a h i hi
  let v := ∑ k ∈ s, a k • e k
  have he : (ReversibleQuotient.transient F).mkQ v = 0 := by
    unfold v
    simpa only [map_sum, map_smul] using h
  have hv : F v = v := by simp only [v, map_sum, map_smul, fixed]
  obtain ⟨n, hn⟩ := (Submodule.Quotient.mk_eq_zero (ReversibleQuotient.transient F)).mp he
  rw [pow_apply_eq_iterate, Function.iterate_fixed hv] at hn
  exact linearIndependent_iff'.mp (sector_independent L ord seen) s a hn i hi

end Curvy.ArithmeticSpecialization
