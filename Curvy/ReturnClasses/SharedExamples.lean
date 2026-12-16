module

public import Curvy.ReturnClasses.SharedCRT

/-! # Two residual primes on two faces

The shared middle label can obstruct two separately feasible congruences.
A second example detects the multiplicity lost by ignoring the kernel.
-/

@[expose] public section
namespace Curvy.ReturnClasses.Shared
open ThreeSites Companions
noncomputable section

def distinct : Chain := ⟨1,8,19,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
def repeated : Chain := ⟨8,1,8,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩

private theorem first {t : Triple} (h : t.N = 72) {k : ℕ} (hk : 3 ≤ k) :
    t.M = 12 ∧ level t k := by
  have hp : t.N.primeFactors = {2,3} := by
    rw [h, show 72 = 2^3 * 3^2 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow _ (by decide), Nat.primeFactors_pow _ (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    simp
  constructor
  · rw [Triple.M, Triple.D, radical, hp, h]
    norm_num
  · intro i
    have he : i.val = 2 ∨ i.val = 3 := by simpa [hp] using i.property
    have h4 : ¬ i.val^4 ∣ t.N := by rcases he with e|e <;> rw [e,h] <;> decide
    rw [(Nat.prime_of_mem_primeFactors i.property).pow_dvd_iff_le_factorization t.hN.ne'] at h4
    omega

private theorem second {k : ℕ} (hk : 3 ≤ k) :
    distinct.bdSum.M = 36 ∧ level distinct.bdSum k := by
  have hp : distinct.bdSum.N.primeFactors = {2,3,19} := by
    rw [show distinct.bdSum.N = 2^3 * 3^3 * 19 by decide,
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_pow _ (by decide),
      Nat.primeFactors_pow _ (by decide), Nat.prime_two.primeFactors, Nat.prime_three.primeFactors,
      (show Nat.Prime 19 by decide).primeFactors]
    simp
  constructor
  · rw [Triple.M, Triple.D, radical, hp, show distinct.bdSum.N = 4104 by decide]
    norm_num
  · intro i
    have he : i.val = 2 ∨ i.val = 3 ∨ i.val = 19 := by simpa [hp] using i.property
    have h4 : ¬ i.val^4 ∣ distinct.bdSum.N := by rcases he with e|e|e <;> rw [e] <;> decide
    rw [(Nat.prime_of_mem_primeFactors i.property).pow_dvd_iff_le_factorization
      distinct.bdSum.hN.ne'] at h4
    omega

theorem twelve_classes :
    Nat.card (H₁ distinct.abSum.M distinct.bdSum.M distinct.a distinct.d) = 12 := by
  rw [(first (t := distinct.abSum) rfl le_rfl).1, (second le_rfl).1]
  change Nat.card (H₁ 12 36 1 19) = 12
  rw [Nat.card_congr (quotient (m := 12) (n := 36) (a := 1) (d := 19)
    (by decide) (by decide)).toEquiv, Nat.card_zmod]
  decide

variable {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l)
include hk hl

theorem distinct_trace (x z : ℕ) :
    trace distinct k l x z = if x ≡ z [MOD 3] then 432 else 0 := by
  obtain ⟨hm,hk'⟩ := first (t := distinct.abSum) rfl hk
  obtain ⟨hn,hl'⟩ := second hl
  have ha : distinct.a.Coprime distinct.abSum.M := by rw [hm]; decide
  have hd : distinct.d.Coprime distinct.bdSum.M := by rw [hn]; decide
  rw [trace_crt distinct hk' hl' ha hd x z]
  simp only [hm, hn, show distinct.d = 19 from rfl, show distinct.a = 1 from rfl,
    show distinct.b = 8 from rfl, show Nat.gcd 12 36 = 12 by decide]
  apply if_congr _ (by norm_num) rfl
  unfold Nat.ModEq
  omega

theorem separate_success_shared_failure :
    Support.readout k distinct.abSum 8 20 = 12 ∧
    Support.readout l distinct.bdSum (19*40) (8*113) = 36 ∧
    trace distinct k l 1 113 = 0 ∧ trace distinct k l 1 109 = 432 ∧
    weight distinct k l 1 44 109 = 432 := by
  obtain ⟨hm,hk'⟩ := first (t := distinct.abSum) rfl hk
  obtain ⟨hn,hl'⟩ := second hl
  rw [distinct_trace hk hl, distinct_trace hk hl, weight,
    Support.score_eq k distinct.abSum hk', Support.score_eq l distinct.bdSum hl',
    Support.score_eq k distinct.abSum hk', Support.score_eq l distinct.bdSum hl']
  simp only [score_residue, ZMod.natCast_eq_natCast_iff, hm, hn]
  norm_num [distinct, Nat.ModEq]

omit hk hl in
theorem four_lifts : Nat.card (δ repeated).ker = 4 := by
  unfold δ
  rw [(first (t := repeated.abSum) rfl le_rfl).1, (first (t := repeated.bdSum) rfl le_rfl).1]
  let _ : NeZero (Nat.lcm 12 12) := ⟨by decide⟩
  change Nat.card {y : Middle 12 12 // differential 12 12 8 8 y = 0} = 4
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

omit hk hl in
theorem repeated_obstruction (x z : ℕ) :
    defect repeated x z = 0 ↔ 4 ∣ x ∧ x ≡ z [MOD 12] := by
  rw [defect, (first (t := repeated.abSum) rfl le_rfl).1, (first (t := repeated.bdSum) rfl le_rfl).1,
    lift]
  let _ : NeZero (Nat.lcm 12 12) := ⟨by decide⟩
  change (∃ y, differential 12 12 8 8 y = ends 12 12 1 x z) ↔ _
  constructor
  · rintro ⟨y,hy⟩
    have h : differential 12 12 8 8 y.val = ends 12 12 1 x z := by
      rwa [ZMod.natCast_zmod_val]
    rw [restriction, ends, one_mul, one_mul, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff,
      ZMod.natCast_eq_natCast_iff] at h
    unfold Nat.ModEq at *
    omega
  · intro h
    refine ⟨↑(2*(x/4)), ?_⟩
    rw [restriction, ends, one_mul, one_mul, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff,
      ZMod.natCast_eq_natCast_iff]
    unfold Nat.ModEq at *
    omega

/-- Both faces now have exactly the primes 2 and 3. Four successful
residues per period give a factor of four over the single-lift value. -/
theorem repeated_trace (x z : ℕ) :
    trace repeated k l x z = if 4 ∣ x ∧ x ≡ z [MOD 12] then 576 else 0 := by
  classical
  obtain ⟨hm,hk'⟩ := first (t := repeated.abSum) rfl hk
  obtain ⟨hn,hl'⟩ := first (t := repeated.bdSum) rfl hl
  rw [trace_eq repeated hk' hl', four_lifts]
  exact if_congr (repeated_obstruction x z) (by norm_num [hm,hn]) rfl

end
end Curvy.ReturnClasses.Shared
