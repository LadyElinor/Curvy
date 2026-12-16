module

public import Curvy.Jet.Gap
public import Curvy.ReturnClasses.JointDeterminant

/-! # A mixed return coefficient for the global integer class

At support primes keep one further digit of each mark. As before each
unpaired trace depends only on the radical. The mixed coefficient now
selects the arithmetic derivative class. Uniform averaging over all
refinements of the zero residual class restores the old reuse trace.
-/

@[expose] public section
noncomputable section
namespace Curvy.JetContent
open ThreeSites ReturnClasses Finset
open scoped Classical

variable (t : Triple) {x y m r : ℕ}

def full : Family (Place t) where
  p i := i.val
  depth i := t.N.factorization i.val
  pos i := (Nat.prime_of_mem_primeFactors i.property).pos

theorem one_digit (i : Place t) : (full t).depth i = (places t).depth i + 1 :=
  (raw_depth t i).symm

theorem full_order : Nat.card (full t).Cohomology = t.N := by
  rw [Family.size]
  exact (prod_coe_sort t.N.primeFactors (fun p => p ^ t.N.factorization p)).trans
    (Nat.prod_primeFactors_pow_factorization t.hN.ne').symm

theorem ordinary_trace (u j : ℕ) :
    ((full t).tensor (fun _ => u) ^ (j+1)).trace ^ 2 = 1 / ((t.D : ℝ)^(j+1)) := by
  rw [Family.tensor_trace]
  have e := ordinary t u j
  rw [Family.tensor_trace] at e
  exact e

private theorem crt (s : Finset ℕ) (d : ℕ → ℕ) (h : ∀ p ∈ s, p.Prime) (u v : ℕ) :
    u ≡ v [MOD ∏ p ∈ s, p ^ d p] ↔ ∀ p ∈ s, u ≡ v [MOD p ^ d p] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]; omega
  | @insert p s hp ih =>
    rw [forall_mem_insert] at h
    have hc : Nat.Coprime (p^d p) (∏ q ∈ s, q ^ d q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        Nat.coprime_pow_primes _ _ h.1 (h.2 q hq) (fun e => hp (e ▸ hq))
    rw [prod_insert hp, ← Nat.modEq_and_modEq_iff_modEq_mul hc, ih h.2, forall_mem_insert]

theorem full_vanish (u v : ℕ) :
    (full t).obstruction (fun _ => u) (fun _ => v) = 0 ↔ u ≡ v [MOD t.N] := by
  have e := crt t.N.primeFactors (fun p => t.N.factorization p)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) u v
  rw [← Nat.prod_primeFactors_pow_factorization t.hN.ne'] at e
  rw [Family.vanish,e]
  exact ⟨fun h p hp => h ⟨p,hp⟩, fun h i => h i.val i.property⟩

def traceAt (u v : ℕ) : ℝ :=
  ∏ i : Place t, Joint.extract ((full t).p i)
    (Joint.joint ((full t).p i) ((full t).depth i) u v)

theorem full_readout (u v : ℕ) :
    traceAt t u v = if u ≡ v [MOD t.N] then (t.N : ℝ) else 0 := by
  rw [traceAt, Joint.product (full t) (fun _ => u) (fun _ => v),
    Family.detect, full_order]
  exact if_congr (full_vanish t u v) rfl rfl

/-- For an oriented pair the full coefficient detects the exact output condition. -/
theorem read_compatible (hr : residue t r) (he : t.a*y = t.b*x + m) :
    traceAt t (t.a*y) (t.b*x+r) = if compatible t x y then (t.N : ℝ) else 0 := by
  rw [full_readout, he]
  refine if_congr ?_ rfl rfl
  rw [determinant t he, one_class t hr]
  exact ⟨Nat.ModEq.add_left_cancel' _, fun h => h.add_left _⟩

theorem detects_sharp (hr : residue t r) (hm : 0 < m) :
    traceAt t m r ≠ 0 ↔ ∃ x y, 0 < x ∧ x ≤ t.a * (1 + 9^t.N.primeFactors.card) ∧
      0 < y ∧ sharpTriple t x y ∧ t.a*y = t.b*x + m := by
  rw [sharp_spectrum t hm, one_class t hr, full_readout]
  have hN : (t.N : ℝ) ≠ 0 := by exact_mod_cast t.hN.ne'
  split <;> simp_all

/-- Average over exactly D refinements. This recovers the previous
mixed trace on the same pair without changing the forward trace. -/
theorem average_reuse (he : t.a*y = t.b*x + m) :
    (∑ j ∈ range t.D, traceAt t m (t.M*j)) / (t.D : ℝ) = score t (t.b*x) (t.a*y) := by
  rw [scored_determinant t he]
  simp only [full_readout]
  by_cases hd : t.M ∣ m
  · rw [ite_eq_left hd]
    obtain ⟨k,rfl⟩ := hd
    have h (j : ℕ) : t.M*k ≡ t.M*j [MOD t.N] ↔ k ≡ j [MOD t.D] := by
      rw [← t.factor, mul_comm t.D, Nat.ModEq.mul_left_cancel_iff' t.M_pos.ne']
    have hj := Nat.mod_lt k t.D_pos
    rw [sum_eq_single_of_mem (k % t.D) (mem_range.mpr hj)]
    · rw [ite_eq_left ((h _).mpr (Nat.mod_modEq _ _).symm),
        div_eq_iff (by exact_mod_cast t.D_pos.ne'), mul_comm]
      exact_mod_cast t.factor.symm
    · intro i hi hne
      exact ite_eq_right fun hit => hne ((((h i).mp hit).symm.trans
        (Nat.mod_modEq _ _).symm).eq_of_lt_of_lt (mem_range.mp hi) hj)
  · rw [ite_eq_right hd, sum_eq_zero, zero_div]
    exact fun i _ => ite_eq_right fun hit => hd
      ((hit.dvd_iff (show t.M ∣ t.N by rw [← t.factor]; exact dvd_mul_left _ _)).mpr
        (dvd_mul_right _ _))

end Curvy.JetContent
end
