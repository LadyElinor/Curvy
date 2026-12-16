module

public import Curvy.ReturnClasses.SpectralLoss
public import Curvy.ReturnClasses.SharedExamples

/-! # Distinguishing residues, orientation and primitivity on the same diagram -/

@[expose] public section
namespace Curvy.ReturnClasses.Four.Examples
open Companions ThreeSites Marked
noncomputable section

local notation "Q" => Shared.distinct

private theorem values :
    A Q = 1 ∧ D Q = 1 ∧ B Q = 4 ∧ F Q = 2 ∧ C Q = 3 ∧ E Q = 9 := by
  change layer 1 = 1 ∧ layer 19 = 1 ∧ layer 8 = 4 ∧ layer 28 = 2 ∧
    layer 9 = 3 ∧ layer 27 = 9
  have hpow (p k n : ℕ) (h : p.Prime) (hk : k ≠ 0) (e : n = p^k) :
      n.primeFactors = {p} := by rw [e,Nat.primeFactors_pow _ hk,h.primeFactors]
  have h28 : Nat.primeFactors 28 = {2,7} := by
    rw [show 28 = 4 * 7 by decide, Nat.primeFactors_mul (by decide) (by decide),
      hpow 2 2 _ Nat.prime_two (by decide) (by decide), (show Nat.Prime 7 by decide).primeFactors]
    simp
  simp only [layer, radical, (show Nat.Prime 19 by decide).primeFactors,
    hpow 2 3 8 Nat.prime_two (by decide) (by decide), h28,
    hpow 3 2 9 Nat.prime_three (by decide) (by decide),
    hpow 3 3 27 Nat.prime_three (by decide) (by decide)]
  norm_num

private theorem tests (y z : ℕ) : δ Q y = target Q 1 z ↔
    4 ∣ y ∧ 2 ∣ 1+y+z ∧ 3 ∣ 1+y ∧ 9 ∣ y+z := by
  obtain ⟨ha,hd,hb,hf,hc,he⟩ := values
  simp only [six_layers,ha,hd,hb,hf,hc,he,one_dvd,true_and]

theorem endpoints (x z : ℕ) : passes Q x z ↔ x ≡ z [MOD 6] := by
  obtain ⟨ha,hd,hb,hf,hc,he⟩ := values
  simp only [passes,ha,hd,hb,hf,hc,he,one_dvd,true_and,Nat.ModEq,
    show Nat.gcd 4 2 = 2 by decide, show Nat.gcd 3 9 = 3 by decide]
  omega

theorem sizes : period Q = 36 ∧ Shared.distinct.minima.product = 46656 ∧ Nat.card (H₁ Q) = 1296 := by
  obtain ⟨ha,hd,hb,hf,hc,he⟩ := values
  have e : Shared.distinct.minima = ⟨12,36,6,18⟩ := by
    rw [Chain.minima,layers,layers,layers,layers]
    change Profile.mk (A Q * B Q * C Q) (B Q * D Q * E Q) (C Q * D Q * F Q)
      (A Q * E Q * layer (Shared.distinct.a+(Shared.distinct.b+Shared.distinct.d))) = _
    rw [← add_assoc, ha,hd,hb,hf,hc,he]
    change Profile.mk 12 36 6 (1 * 9 * F Q) = _
    rw [hf]
  have h := cohomology_size Q
  rw [effective_eq,hb,hf,hc,he,e] at h
  change Nat.card (H₁ Q) * 36 = 46656 at h
  unfold period
  rw [e]
  exact ⟨by decide,by decide,by omega⟩

variable {K : Caps} (hK : Ready Q K)
include hK

theorem two_only : Shared.trace Q 3 3 1 112 = 432 ∧ (operator Q K 1 112).trace = 0 := by
  constructor
  · rw [Shared.distinct_trace le_rfl le_rfl,ite_eq_left (by decide)]
  · by_contra h
    exact (show ¬ 1 ≡ 112 [MOD 6] by decide)
      ((endpoints ..).mp ((trace_passes _ hK ..).mp h))

theorem orientation_fails : (operator Q K 1 25).trace ≠ 0 ∧
    ¬ ∃ y : ℕ, 8 < y ∧ 19*y < 8*25 ∧ signal Q K 1 y 25 ≠ 0 := by
  refine ⟨(trace_passes _ hK ..).mpr ((endpoints ..).mpr (by decide)),?_⟩
  rintro ⟨y,hl,hu,hn⟩
  have h := (tests ..).mp ((nonzero _ hK ..).mp hn)
  omega

theorem primitive_fails :
    (8 < 20 ∧ 19*20 < 8*115 ∧ signal Q K 1 20 115 ≠ 0) ∧
      (primitiveOp Q K 1 115).trace = 0 := by
  refine ⟨⟨by decide,by decide,(nonzero _ hK ..).mpr ((tests ..).mpr (by decide))⟩,?_⟩
  by_contra h
  obtain ⟨y,⟨_,_,_,ho,hp⟩,hn⟩ := (primitive_iff _ hK ..).mp h
  have ht := (tests ..).mp ((nonzero _ hK ..).mp hn)
  change 8*1 < 1*y ∧ 19*y < 8*115 at ho
  have hy : y = 20 := by omega
  subst y
  exact (show ¬ Nat.Coprime 20 115 by decide) hp.2.1

/-- Checking only 0 ≤ y < 36 would miss this lift. -/
theorem beyond_period : effective Q = 36 ∧ (primitiveOp Q K 1 109).trace ≠ 0 ∧
    ∀ y : ℕ, legal Q 1 y 109 → signal Q K 1 y 109 ≠ 0 → y = 44 := by
  obtain ⟨_,_,hb,hf,hc,he⟩ := values
  refine ⟨by rw [effective_eq,hb,hf,hc,he]; decide,?_,?_⟩
  · refine (primitive_iff _ hK ..).mpr ⟨44,?_,(nonzero _ hK ..).mpr ((tests ..).mpr (by decide))⟩
    unfold legal primitive
    decide
  · rintro y ⟨_,_,_,ho,_⟩ hn
    have ht := (tests ..).mp ((nonzero _ hK ..).mp hn)
    change 8*1 < 1*y ∧ 19*y < 8*109 at ho
    omega

/-- Even the two endpoints and the orientation can be held fixed. -/
theorem fixed_endpoints : legal Q 1 44 109 ∧ legal Q 1 9 109 ∧
    observe Q K 1 44 109 = observe Q K 1 9 109 ∧
    signal Q K 1 44 109 ≠ 0 ∧ signal Q K 1 9 109 = 0 := by
  refine ⟨by unfold legal primitive; decide,by unfold legal primitive; decide,
    by rw [forget,forget],(nonzero _ hK ..).mpr ((tests ..).mpr (by decide)),?_⟩
  by_contra hn
  exact (show ¬ 4 ∣ 9 by decide) ((tests ..).mp ((nonzero _ hK ..).mp hn)).1

end
end Curvy.ReturnClasses.Four.Examples
