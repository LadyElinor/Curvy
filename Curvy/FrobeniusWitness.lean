module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Residue characteristics detecting a cube-root phase

For each a=i+1, there are infinitely many odd primes q at which the
order of 3 is 2^(k+1) times 3^a. The proof uses a prime divisor of
the sixth cyclotomic polynomial at 3^(2^k * 3^i).
-/

@[expose] public section

namespace Curvy.FrobeniusWitness

/-- A composite input is allowed. At the end we take any prime divisor. -/
def candidate (x : ℕ) := x * (x - 1) + 1

theorem candidate_odd (x : ℕ) : ¬ 2 ∣ candidate x := by
  cases x with
  | zero => decide
  | succ x =>
    simp only [candidate, Nat.succ_sub_one]
    rcases Nat.even_or_odd x with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [hy, Nat.mul_add]
      omega
    · rw [hy, show 2*y + 1 + 1 = (y+1)+(y+1) by omega, Nat.add_mul]
      omega

theorem candidate_relation {x q : ℕ} (hx : 1 ≤ x) (hq : q ∣ candidate x) :
    (x : ZMod q)^2 - x + 1 = 0 := by
  have hd := (ZMod.natCast_eq_zero_iff _ _).mpr hq
  rw [candidate, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hx, Nat.cast_one] at hd
  rw [← hd]
  ring

theorem divisor_order (i k q : ℕ) (hp : q.Prime)
    (hd : q ∣ candidate (3^(2^k * 3^i))) :
    q ≠ 2 ∧ q ≠ 3 ∧ orderOf (3 : ZMod q) = 2^(k+1) * 3^(i+1) := by
  let : Fact q.Prime := ⟨hp⟩
  let r := 2^k * 3^i
  have hr : 0 < r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hx : 1 < 3^r := one_lt_pow₀ (by decide : 1 < (3 : ℕ)) hr.ne'
  have h := candidate_relation hx.le hd
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  let x := (3 : ZMod q)^r
  change x^2 - x + 1 = 0 at h
  have h2 : q ≠ 2 := by
    rintro rfl
    exact candidate_odd _ hd
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro he
    have hx0 : x = 0 := by simp [x, he, zero_pow hr.ne']
    simp [hx0] at h
  have h2' : (2 : ZMod q) ≠ 0 := by
    intro he
    have hd2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa only [Nat.cast_ofNat] using he)
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2)
  have cube : x^3 = -1 := by
    calc
      _ = (x+1)*(x^2-x+1)-1 := by ring
      _ = _ := by rw [h]; ring
  have square : x^2 ≠ 1 := by
    intro he
    have hx2 : x = 2 := by
      calc
        x = x^2+1-(x^2-x+1) := by ring
        _ = 2 := by rw [h, he]; ring
    exact h3 (by rw [← h]; rw [hx2]; ring)
  refine ⟨h2, fun he => h3 (by rw [← Nat.cast_ofNat (R := ZMod q) (n := 3),
    ← he, ZMod.natCast_self]), ?_⟩
  have eqn : 2^(k+1) * 3^(i+1) = r * 6 := by unfold r; rw [pow_succ, pow_succ]; ring
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [eqn, show r * 6 = r * 3 * 2 by ring, pow_mul, pow_mul]
    change (x^3)^2 = 1
    rw [cube]
    ring
  intro p hp' hpd
  rcases hp'.dvd_mul.mp hpd with ha | hb
  · have hpe := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp (hp'.dvd_of_dvd_pow ha)
    rw [hpe, eqn, show r * 6 = r * 3 * 2 by ring, Nat.mul_div_cancel _ (by decide), pow_mul]
    change x^3 ≠ 1
    rw [cube]
    intro he
    exact h2' (by simpa only [one_add_one_eq_two] using neg_eq_iff_add_eq_zero.mp he)
  · have hpe := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_three).mp (hp'.dvd_of_dvd_pow hb)
    rw [hpe, eqn, show r * 6 = r * 2 * 3 by ring, Nat.mul_div_cancel _ (by decide), pow_mul]
    exact square

theorem witnesses (i : ℕ) :
    ∃ q : ℕ → ℕ, Function.Injective q ∧ ∀ k, (q k).Prime ∧ q k ≠ 2 ∧ q k ≠ 3 ∧
      orderOf (3 : ZMod (q k)) = 2^(k+1) * 3^(i+1) := by
  have ex (k : ℕ) : ∃ p, p.Prime ∧ p ∣ candidate (3^(2^k * 3^i)) := by
    have hr : 0 < 2^k * 3^i := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have hx : 1 < 3^(2^k * 3^i) := one_lt_pow₀ (by decide : 1 < (3 : ℕ)) hr.ne'
    apply Nat.exists_prime_and_dvd
    unfold candidate
    have := Nat.mul_pos (Nat.zero_lt_of_lt hx) (Nat.sub_pos_of_lt hx)
    omega
  choose q hp hd using ex
  have ord (k : ℕ) := divisor_order i k (q k) (hp k) (hd k)
  refine ⟨q, ?_, fun k => ⟨hp k, ord k⟩⟩
  intro k l h
  have he := (ord k).2.2
  rw [h, (ord l).2.2] at he
  exact Nat.succ.inj (Nat.pow_right_injective (by decide : 2 ≤ 2)
    (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) he.symm))

/-- Raising the residual 3 to 2^j removes precisely the dyadic part.
At a 3^a-th root the additional power 3^a in the character cancels the root. -/
theorem residual_phase {G : Type*} [Monoid G] (w : G) (a k j : ℕ)
    (ho : orderOf (w^(3^a)) = 2^k * 3^a) (hj : k ≤ j) :
    orderOf (w^(2^j * 3^a)) = 3^a := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.mul_comm, pow_mul, pow_add, pow_mul]
  have h := orderOf_pow_of_dvd (x := w^(3^a)) (n := 2^k) (Nat.pow_pos (by decide)).ne'
    (ho.symm ▸ dvd_mul_right _ (3^a))
  rw [ho, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))] at h
  have hc : (orderOf ((w^(3^a))^(2^k))).Coprime (2^t) := by
    rw [h]
    exact Nat.coprime_pow_primes a t Nat.prime_three Nat.prime_two (by decide)
  exact hc.orderOf_pow.trans h

end Curvy.FrobeniusWitness
