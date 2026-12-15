module

public import Curvy.PrimeOrders.MeasuredPeak

/-! # Transport to Frobenius slots

A slot evaluates the same integral input after applying Frobenius.
Surjectivity at any one slot does not assert independent choices across slots.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Periods

open WittVector Coefficients TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime]

def φ (p : ℕ) [Fact p.Prime] : ℕ → W p ≃+* W p
  | 0 => RingEquiv.refl _
  | k+1 => (φ p k).trans (WittVector.frobeniusEquiv p (Tilt p))

def atSlot (k : ℕ) (p : ℕ) [Fact p.Prime] : W p →+* ℂ_[p] :=
  (θ p).comp (φ p k).toRingHom

theorem phi_teich (k : ℕ) (x : Tilt p) :
    φ p k (teichmuller p x) = (teichmuller p x)^(p^k) := by
  induction k with
  | zero => simp [φ]
  | succ k ih =>
    rw [φ,RingEquiv.trans_apply,ih,map_pow,WittVector.frobeniusEquiv_apply,
      frobenius_eq_map_frobenius,map_teichmuller,_root_.frobenius_def,
      map_pow,← pow_mul,pow_succ']

@[simp] theorem slot_bracket (k : ℕ) (x : O p) :
    atSlot k p (bracket x) = inc p x ^ (p^k) := by
  change θ p (φ p k (teichmuller p (roots x))) = _
  rw [phi_teich,map_pow,theta_teich,untilt_roots]

theorem slot_kernel (k : ℕ) (w : W p) :
    atSlot k p w = 0 ↔ (φ p k).symm (ξ p) ∣ w := by
  change θ p (φ p k w) = 0 ↔ _
  rw [theta_zero]
  constructor
  · intro h
    simpa only [RingEquiv.symm_apply_apply] using map_dvd (φ p k).symm h
  · intro h
    simpa only [RingEquiv.apply_symm_apply] using map_dvd (φ p k) h

theorem slot_bound (k : ℕ) (w : W p) : ‖atSlot k p w‖ ≤ 1 := theta_bound _

theorem slot_xi (k : ℕ) (p : ℕ) [Fact p.Prime] :
    ‖atSlot k p (ξ p)‖ ≤ ‖(p:ℂ_[p])‖ := by
  rw [ξ,map_sub,map_natCast,slot_bracket,map_natCast,sub_eq_add_neg]
  refine plus le_rfl ?_
  rw [norm_neg,norm_pow]
  exact pow_le_of_le_one (norm_nonneg _) (small p).le
    (pow_ne_zero k (Fact.out : p.Prime).ne_zero)

/-- The lower valuation transports up to the first integral step. -/
theorem transport (k : ℕ) (w : W p) :
    ‖atSlot k p w‖ ≤ max ‖(p:ℂ_[p])‖ (‖θ p w‖^(p^k)) := by
  let x := fontaineTheta (O p) p w
  obtain ⟨v,hv⟩ := (theta_zero (w-bracket x)).mp (by rw [map_sub,theta_bracket]; exact sub_self _)
  have h := congrArg (atSlot k p) hv
  rw [map_sub,map_mul,slot_bracket] at h
  have he := mul_le_of_le_one_right (norm_nonneg (atSlot k p (ξ p))) (slot_bound k v)
  apply (perturb (y:=inc p x ^ (p^k)) ?_).mpr
  · rw [norm_pow];exact le_max_right _ _
  · rw [h,norm_mul]
    exact (he.trans (slot_xi k p)).trans (le_max_left _ _)

def slotScale (k : ℕ) (t : O p) := read p (φ p k (bracket t))

theorem slot_scale (k : ℕ) {t : O p} (ht : inc p t ≠ 0) :
    (slotScale k t).fst = inc p t ^ (p^k) ∧
      Fits ‖(slotScale k t).fst‖ (slotScale k t) := by
  have h : (read p (bracket t)).fst = inc p t := by rw [read_bracket,coord_fst]
  rw [slotScale,bracket,phi_teich,map_pow]
  exact ⟨by rw [fst_pow]; exact congrArg (· ^ (p^k)) h,
    scale_pow (bracket_fit t) (h.trans_ne ht) _⟩

def move (k : ℕ) (w : Input p) : Input p := (φ p k w.1,φ p k w.2)

def slotColumn (k : ℕ) (t : O p) (w : Input p) :=
  column (slotScale k t) (move k w)

def slotProducts (k : ℕ) (t : O p) (s : ℂ_[p]) : Set ℝ :=
  {x | ∃ w v : Input p, (output s (slotColumn k t v)).fst = 0 ∧
    ‖(output s (slotColumn k t w)).fst‖ * ‖(output s (slotColumn k t v)).snd‖ = x}

theorem slot_range (k : ℕ) (t : O p) (s : ℂ_[p]) :
    slotProducts k t s = pivots s (slotScale k t) := by
  have onto (w : Input p) : ∃ v, move k v = w :=
    ⟨((φ p k).symm w.1,(φ p k).symm w.2),by simp [move]⟩
  ext x
  constructor
  · rintro ⟨w,v,hk,hx⟩
    exact ⟨move k w,move k v,hk,hx⟩
  · rintro ⟨w,v,hk,hx⟩
    obtain ⟨a,rfl⟩ := onto w
    obtain ⟨b,rfl⟩ := onto v
    exact ⟨a,b,hk,hx⟩

theorem size_mul_nat (p n : ℕ) (x : ℝ) : size p (n*x) = size p x ^ n := by
  rw [size,size,← Real.exp_nat_mul]
  congr 1
  ring

theorem realized (p : ℕ) [Fact p.Prime] {x : ℚ} (hx : 0 ≤ x) :
    ∃ t : O p, inc p t ≠ 0 ∧ ‖inc p t‖ = size p (x/2) := by
  obtain ⟨y,hy⟩ := rational_scale p (x/2)
  rw [Rat.cast_div,Rat.cast_ofNat] at hy
  have h : ‖y‖ ≤ 1 := by
    rw [hy,size,Real.exp_le_one_iff,ThreeSites.L]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (Real.log_natCast_nonneg p)
  exact ⟨⟨y,(mem_iff _).mpr h⟩,norm_ne_zero_iff.mp (hy.trans_ne (Real.exp_pos _).ne'),hy⟩

theorem slot_max (k : ℕ) {t : O p} (ht : inc p t ≠ 0) {x : ℝ}
    (hx : ‖inc p t‖ = size p (x/2)) (s : ℂ_[p]) :
    IsGreatest (slotProducts k t s) (profile s ((p:ℝ)^k*x)) := by
  obtain ⟨he,hf⟩ := slot_scale k ht
  have h := pivot_max hf (he.trans_ne (pow_ne_zero _ ht)) s
  rw [he,norm_pow,hx,← size_mul_nat,Nat.cast_pow,← mul_div_assoc] at h
  rw [slot_range]
  exact h

/-- A single bracket works at all slots. The maximum in each slot
ranges over its own choices of the two Witt inputs. -/
theorem measured_slots (hp : 5 ≤ p) (a : ThreeSites.Triple) {x : ℚ} (hx : 0 ≤ x)
    {i j r u ζ : PadicAlgCl p}
    (hm : 3 ≤ a.c.factorization p) (hi : i^2 = -1) (hj : j^2 = -1)
    (hr : r^4 = LocalX.base a p) (ha : ‖r-1‖ < 1) (hu : u ∈ points i (j*r))
    (hz : ζ^2+ζ+1 = 0) :
    let m := a.c.factorization p
    let e := if p ∣ m then m else m-1
    ∃ v : PadicAlgCl p, v^3 = i*j ∧ primitive ζ v ∧
      ∃ t : O p, inc p t ≠ 0 ∧ ‖inc p t‖ = size p (x/2) ∧
        ∀ y : PadicAlgCl p, (coeffs p).Good 1 y → ‖y‖ = 1 → ∀ k : ℕ,
          IsGreatest (slotProducts k t ((det ζ v u/y : PadicAlgCl p) : ℂ_[p]))
            (size p (Frequencies.two ((p:ℝ)^k*x) m e)) := by
  obtain ⟨v,hv,hv',h⟩ := measured_profile hp a hm hi hj hr ha hu hz
  obtain ⟨t,ht,hx'⟩ := realized p hx
  refine ⟨v,hv,hv',t,ht,hx',fun y gy hy k => ?_⟩
  rw [← h y gy hy]
  exact slot_max k ht hx' _

end Curvy.PrimeOrders.LocalX.Periods
end
