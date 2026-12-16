module

public import Curvy.PrimeOrders.FrobeniusSlots

/-! # The lower kernel and the first shared upper reading

Clear the common inverse scale by multiplying by T. The lower kernel
then produces a single Witt vector y that works for every upper slot.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Periods

open WittVector TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {t s : O p}

def joined (s t : O p) (w : Input p) :=
  bracket t ^ 2 * w.1 + bracket s * w.2

theorem bracket_dvd (h : ‖inc p s‖ ≤ ‖inc p t‖^2) : bracket t ^ 2 ∣ bracket s := by
  rw [bracket,bracket,← map_pow]
  apply map_dvd
  apply tilt_dvd
  rwa [map_pow,untilt_roots,untilt_roots,map_pow,norm_pow]

/-- Both components vanish, the zeroth coordinate and the first-order reading. -/
def lowerZero (s t : O p) (w : Input p) :=
  output (inc p s) (slotColumn 0 t w) = 0

theorem clear_scale (k : ℕ) (ht : inc p t ≠ 0) (s : O p) (w : Input p) :
    slotScale k t * output (inc p s) (slotColumn k t w) =
      read p (φ p k (bracket t ^ 2 * w.1)) + inl (inc p s)*read p (φ p k w.2) := by
  have hn := (slot_scale k ht).1.trans_ne (pow_ne_zero _ ht)
  let T := slotScale k t
  let a := read p (φ p k w.1)
  let b := read p (φ p k w.2)
  rw [map_mul (φ p k),map_pow (φ p k),map_mul (read p),map_pow (read p)]
  change T * (T*a + inl (inc p s)*(T⁻¹*b)) = T^2*a + inl (inc p s)*b
  rw [mul_add,← mul_assoc,← sq,mul_left_comm T (inl (inc p s)),← mul_assoc T T⁻¹,
    TrivSqZeroExt.mul_inv_cancel hn,one_mul]

theorem lower_eq (ht : inc p t ≠ 0) (s : O p) (w : Input p) (hz : lowerZero s t w) :
    θ p (joined s t w) = 0 ∧ δ p (joined s t w) + D (inc p s)*θ p w.2 = 0 := by
  have he := clear_scale 0 ht s w
  unfold lowerZero at hz
  rw [hz,mul_zero] at he
  simp only [φ,RingEquiv.refl_apply] at he
  rw [read_eq,read_eq] at he
  have a := congrArg fst he.symm
  have b := congrArg snd he.symm
  simp only [fst_add,fst_mul,fst_inl,coord_fst,fst_zero] at a
  simp only [snd_add,DualNumber.snd_mul,fst_inl,snd_inl,coord_fst,coord_snd,zero_mul,
    add_zero,snd_zero] at b
  have hd : δ p (bracket s) = - D (inc p s) := by rw [D_inc,neg_neg]
  rw [joined,map_add,map_mul (θ p) (bracket s),map_add,delta_mul (bracket s),theta_bracket,hd]
  refine ⟨a,?_⟩
  convert b using 1
  ring

theorem lower_factor (ht : inc p t ≠ 0) (h : ‖inc p s‖ ≤ ‖inc p t‖^2)
    {w : Input p} (hz : lowerZero s t w) :
    ∃ y : W p, joined s t w = bracket t^2 * (ξ p*y) ∧
      inc p t ^ 2 * θ p y + D (inc p s)*θ p w.2 = 0 := by
  obtain ⟨a,b⟩ := lower_eq ht s w hz
  have hd : bracket t^2 ∣ joined s t w :=
    dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (bracket_dvd h) _)
  obtain ⟨u,hu⟩ := hd
  rw [hu,map_mul,map_pow,theta_bracket] at a
  obtain ⟨y,hy⟩ := (theta_zero u).mp ((mul_eq_zero.mp a).resolve_left (pow_ne_zero _ ht))
  rw [hy] at hu
  rw [hu,delta_mul,delta_mul,map_mul,theta_xi,delta_xi,zero_mul,zero_mul,zero_add,
    mul_one,zero_mul,add_zero,map_pow,theta_bracket] at b
  exact ⟨y,hu,b⟩

/-- The common factor and the discrepancy between s and s^q are both
visible before norms are taken. -/
theorem high_eq (k : ℕ) (ht : inc p t ≠ 0) {w : Input p} {y : W p}
    (he : joined s t w = bracket t^2 * (ξ p*y)) :
    inc p t ^ (p^k) * (output (inc p s) (slotColumn k t w)).fst =
      (inc p s - inc p s ^ (p^k)) * atSlot k p w.2 +
      (inc p t ^ (p^k))^2 * (atSlot k p (ξ p) * atSlot k p y) := by
  have e := congrArg fst (clear_scale k ht s w)
  rw [fst_mul,(slot_scale k ht).1,fst_add,fst_mul,fst_inl,read_eq,coord_fst,read_eq,coord_fst] at e
  have h := congrArg (atSlot k p) he
  rw [joined,map_add,map_mul _ (bracket s),map_mul _ _ (ξ p*y),map_pow,slot_bracket,
    slot_bracket,map_mul _ (ξ p)] at h
  rw [e,← h]
  change atSlot k p (bracket t ^ 2 * w.1) + inc p s * atSlot k p w.2 = _
  ring

end Curvy.PrimeOrders.LocalX.Periods
end
