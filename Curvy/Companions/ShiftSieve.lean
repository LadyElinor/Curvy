module

public import Curvy.Companions.Sieve

/-! # Avoiding at most two residues at each prime

The offsets r forbid the shifts j with p ∣ r + j. We count on an
auxiliary congruence class so that each excluded residue introduces
one more coprime modulus. The error grows by at most a factor of three.
-/

@[expose] public section
namespace Curvy.ShiftSieve
open Finset
open scoped Classical
noncomputable section

variable (B : ℕ → Finset ℕ)

def allowed (s : Finset ℕ) (j : ℕ) : Prop :=
  ∀ p ∈ s, ∀ r ∈ B p, ¬ p ∣ r+j

def valid (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, p.Prime ∧ (B p).card ≤ 2 ∧ (B p).card < p ∧ ∀ r ∈ B p, r < p

def density (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 - ((B p).card:ℝ) / p)

def mass (s : Finset ℕ) (L q A : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 L, if q ∣ A+j ∧ allowed B s j then (1:ℝ) else 0

private lemma meet {q p : ℕ} (hq : q.Coprime p) (A r j : ℕ) :
    q*p ∣ (Nat.chineseRemainder hq A r).val + j ↔ q ∣ A+j ∧ p ∣ r+j := by
  have h := (Nat.chineseRemainder hq A r).property
  rw [← (h.1.add_right j).dvd_iff (dvd_refl q), ← (h.2.add_right j).dvd_iff (dvd_refl p)]
  exact ⟨fun e => ⟨dvd_trans (dvd_mul_right _ _) e, dvd_trans (dvd_mul_left _ _) e⟩,
    fun ⟨a,b⟩ => hq.mul_dvd_of_dvd_of_dvd a b⟩

private lemma mass_insert (s : Finset ℕ) (L A : ℕ) {p q : ℕ}
    (hq : q.Coprime p) (hr : ∀ r ∈ B p, r < p) :
    mass B (insert p s) L q A = mass B s L q A -
      ∑ r ∈ B p, mass B s L (q*p) (Nat.chineseRemainder hq A r).val := by
  unfold mass
  rw [sum_comm (s := B p), ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have ins : allowed B (insert p s) j ↔ (∀ r ∈ B p, ¬ p ∣ r+j) ∧ allowed B s j := by
    simp only [allowed, forall_mem_insert]
  simp only [meet, ins]
  by_cases h : q ∣ A+j ∧ allowed B s j
  · simp only [h.1, h.2, true_and, and_true, ↓reduceIte]
    by_cases g : ∀ r ∈ B p, ¬ p ∣ r+j
    · rw [ite_eq_left g, sum_eq_zero (fun r hr' => ite_eq_right (g r hr')), sub_zero]
    · rw [ite_eq_right g]
      push Not at g
      obtain ⟨r,hr',hd⟩ := g
      rw [sum_eq_single_of_mem r hr', ite_eq_left hd, sub_self]
      intro t ht hne
      apply ite_eq_right
      intro he
      have eq : t+j ≡ r+j [MOD p] := (Nat.modEq_zero_iff_dvd.mpr he).trans
        (Nat.modEq_zero_iff_dvd.mpr hd).symm
      exact hne ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl j) eq).eq_of_lt_of_lt
        (hr t ht) (hr r hr'))
  · rw [ite_eq_right (by tauto), ite_eq_right h, sum_eq_zero (by intros; apply ite_eq_right; tauto), sub_zero]

private lemma discrepancy {s : Finset ℕ} (hs : valid B s) (L q A : ℕ) (hq : 0 < q)
    (hc : ∀ p ∈ s, q.Coprime p) :
    |mass B s L q A - (L:ℝ)/q * density B s| < 3^s.card := by
  induction s using Finset.induction_on generalizing q A with
  | empty =>
    have h := CompanionSieve.rounding q A L hq
    rw [← CompanionSieve.count, ← div_eq_mul_inv] at h
    simp only [card_empty, pow_zero, density, prod_empty, mul_one]
    have eq : mass B ∅ L q A =
        ∑ n ∈ Ioc A (A+L), if q ∣ n then (1:ℝ) else 0 := by
      unfold mass
      apply sum_bij (fun j _ => A+j)
      · intro j hj; simp only [mem_Ioc] at *; omega
      · intro i _ j _ he; omega
      · intro j hj; simp only [mem_Ioc] at *; exact ⟨j-A, by omega,by omega⟩
      · intro j _; simp [allowed]
    rwa [eq]
  | @insert p s hp ih =>
    obtain ⟨hpp,hcard,_,hr⟩ := hs p (mem_insert_self _ _)
    have hs' : valid B s := fun r h => hs r (mem_insert_of_mem h)
    have hc' := fun r (h : r ∈ s) => hc r (mem_insert_of_mem h)
    have hcp := hc p (mem_insert_self _ _)
    have hcq : ∀ r ∈ s, (q*p).Coprime r := by
      intro r h
      exact (hc' r h).mul_left (Nat.coprime_primes hpp (hs' r h).1 |>.mpr
        (fun he => hp (he.symm ▸ h)))
    let f := fun r => mass B s L (q*p) (Nat.chineseRemainder hcp A r).val
    let main : ℝ := (L:ℝ)/((q:ℝ)*p) * density B s
    have he : |∑ r ∈ B p, (f r - main)| ≤ 2*3^s.card := by
      apply le_trans (abs_sum_le_sum_abs _ _)
      calc
        _ ≤ ∑ _r ∈ B p, (3:ℝ)^s.card := by
          apply sum_le_sum
          intro r _
          have h := ih hs' _ (Nat.chineseRemainder hcp A r).val (Nat.mul_pos hq hpp.pos) hcq
          rw [Nat.cast_mul] at h
          exact h.le
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    have dm : (L:ℝ)/q * density B (insert p s) =
        (L:ℝ)/q * density B s - ∑ _r ∈ B p, main := by
      rw [density, prod_insert hp, sum_const, nsmul_eq_mul]
      unfold main density
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [mass_insert B s L A hcp hr, dm, sub_sub_sub_comm, ← sum_sub_distrib,card_insert_of_notMem hp,pow_succ]
    exact lt_of_le_of_lt (abs_sub _ _) (by
      have h := add_lt_add_of_lt_of_le (ih hs' q A hq hc') he
      exact h.trans_eq (by ring))

/-- A good shift exists within 9^k trials for k primes. -/
theorem short {s : Finset ℕ} (hs : valid B s) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 9^s.card ∧ allowed B s j := by
  have hd : (1/3:ℝ)^s.card ≤ density B s := by
    rw [← prod_const]
    apply prod_le_prod₀ (fun _ _ => by norm_num)
    intro p hp
    obtain ⟨_,hk,hlt,_⟩ := hs p hp
    have h : 3 * ((B p).card:ℝ) ≤ 2 * p := by exact_mod_cast (show 3*(B p).card ≤ 2*p by omega)
    have hpos : (0:ℝ) < p := by exact_mod_cast (hs p hp).1.pos
    rw [le_sub_comm, div_le_iff₀ hpos]
    linarith
  by_contra! hn
  have hz : mass B s (9^s.card) 1 0 = 0 := by
    apply sum_eq_zero
    intro j hj
    exact ite_eq_right fun h => hn j (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2 h.2
  have h := discrepancy B hs (9^s.card) 1 0 (by decide) (fun _ _ => Nat.coprime_one_left _)
  rw [hz,zero_sub,abs_neg,Nat.cast_one,div_one] at h
  push_cast at h
  apply h.not_ge
  calc
    _ = (9:ℝ)^s.card * (1/3:ℝ)^s.card := by rw [← mul_pow]; norm_num
    _ ≤ _ := (mul_le_mul_of_nonneg_left hd (by positivity)).trans (le_abs_self _)

end
end Curvy.ShiftSieve
