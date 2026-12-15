module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import Mathlib.RingTheory.WittVector.Domain

/-! # The integral tilt of the completed algebraic closure
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Periods

open Filter Topology
variable {p : ℕ} [Fact p.Prime]

abbrev O (p : ℕ) [Fact p.Prime] := ↥𝓞_ℂ_[p]

def inc (p : ℕ) [Fact p.Prime] : O p →+* ℂ_[p] := (𝓞_ℂ_[p]).subtype

theorem inc_injective : Function.Injective (inc p) := Subtype.val_injective

theorem mem_iff (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (x:=x)).symm

theorem bounded (x : O p) : ‖inc p x‖ ≤ 1 := (mem_iff _).mp x.property

theorem norm_p (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ = (p:ℝ)⁻¹ := by
  simpa only [map_natCast, PadicComplex.coe_natCast, Padic.norm_p] using
    PadicComplex.norm_extends' p p

theorem small (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by
  rw [norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem p_ne (p : ℕ) [Fact p.Prime] : (p : ℂ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

theorem dvd_of_norm {x y : O p} (h : ‖inc p x‖ ≤ ‖inc p y‖) : y ∣ x := by
  by_cases hy : inc p y = 0
  · rw [hy,norm_zero] at h
    replace h := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    rw [inc_injective (h.trans (map_zero _).symm)]
    exact dvd_zero _
  refine ⟨⟨inc p x / inc p y, (mem_iff _).mpr ?_⟩, inc_injective ?_⟩
  · rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hy)).mpr h
  · rw [map_mul]
    exact (mul_div_cancel₀ _ hy).symm

theorem norm_of_dvd {x y : O p} (h : y ∣ x) : ‖inc p x‖ ≤ ‖inc p y‖ := by
  obtain ⟨a,rfl⟩ := h
  rw [map_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (bounded _)

scoped instance nonunit (p : ℕ) [Fact p.Prime] : Fact (¬ IsUnit (p : O p)) := by
  constructor
  intro h
  have := norm_of_dvd (show (p : O p) ∣ 1 from h.dvd)
  rw [map_one,norm_one,map_natCast] at this
  exact (small p).not_ge this

theorem vanishing (p : ℕ) [Fact p.Prime] :
    Tendsto (fun n : ℕ => ‖(p : ℂ_[p])‖ ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (small p)

scoped instance complete (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (Ideal.span {(p : O p)}) (O p) where
  haus' := by
    intro x h
    apply inc_injective
    rw [map_zero, ← norm_eq_zero]
    apply le_antisymm _ (norm_nonneg _)
    apply ge_of_tendsto (vanishing p)
    filter_upwards with n
    simp only [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, SModEq.zero,
      Ideal.mem_span_singleton] at h
    simpa only [map_pow, map_natCast, norm_pow] using norm_of_dvd (h n)
  prec' := by
    intro x h
    simp only [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, SModEq.sub_mem,
      Ideal.mem_span_singleton] at h ⊢
    have hd (i j : ℕ) (hij : i ≤ j) : dist (inc p (x i)) (inc p (x j)) ≤ ‖(p:ℂ_[p])‖^i := by
      simpa only [map_sub, map_pow, map_natCast, norm_pow, dist_eq_norm_sub] using
        norm_of_dvd (h hij)
    have hc : CauchySeq (fun i => inc p (x i)) := by
      apply cauchySeq_of_le_tendsto_0 _ _ (vanishing p)
      intro n m i hn hm
      exact (IsUltrametricDist.dist_triangle_max _ (inc p (x i)) _).trans
        (max_le (by rw [dist_comm]; exact hd i n hn) (hd i m hm))
    obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨⟨a, (mem_iff _).mpr (le_of_tendsto ha.norm (Eventually.of_forall fun _ =>
      bounded _))⟩,fun i => dvd_of_norm ?_⟩
    rw [map_sub, map_pow, map_natCast, norm_pow, ← dist_eq_norm_sub]
    exact le_of_tendsto (tendsto_const_nhds.dist ha)
      ((eventually_ge_atTop i).mono (hd i · ·))

abbrev Tilt (p : ℕ) [Fact p.Prime] := PreTilt (O p) p
abbrev W (p : ℕ) [Fact p.Prime] := WittVector p (Tilt p)

open Perfection

def reduceRoots (p : ℕ) [Fact p.Prime] : Perfection (O p) p ≃* Tilt p :=
  quotientMulEquiv p (Ideal.span {(p : O p)})

theorem initial (x : Tilt p) :
    coeffMonoidHom (O p) p 0 ((reduceRoots p).symm x) = x.untilt :=
  coeff_zero_symm_quotientMulEquiv _

theorem root_exists (x : O p) : ∃ y : O p, y ^ p = x := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (inc p x) (Fact.out : p.Prime).pos
  refine ⟨⟨z,(mem_iff _).mpr ?_⟩,inc_injective ?_⟩
  · apply le_of_pow_le_pow_left₀ (Fact.out : p.Prime).ne_zero zero_le_one
    rw [one_pow,← norm_pow,hz]
    exact bounded _
  · rw [map_pow]
    exact hz

open Classical in
/-- Choose compatible roots and normalize the constant sequence at 1. -/
def roots (x : O p) : Tilt p :=
  if x = 1 then 1 else reduceRoots p ⟨Nat.rec x (fun _ y => (root_exists y).choose),
    fun _ => (root_exists _).choose_spec⟩

@[simp] theorem untilt_roots (x : O p) : (roots x).untilt = x := by
  unfold roots
  split
  · subst x; exact map_one _
  · erw [← initial,MulEquiv.symm_apply_apply]
    rfl

@[simp] theorem roots_one : roots (1 : O p) = 1 := by simp [roots]

theorem untilt_zero : PreTilt.untilt (0 : Tilt p) = 0 := map_zero (teichmuller₀ p _)

theorem roots_zero {x : Tilt p} (hx : x.untilt = 0) : x = 0 := by
  apply (reduceRoots p).symm.injective
  apply extMonoid
  intro n
  have hz (y : Tilt p) (hy : y.untilt = 0) :
      coeffMonoidHom (O p) p n ((reduceRoots p).symm y) = 0 :=
    eq_zero_of_pow_eq_zero (n:=p^n) (by rw [coeffMonoidHom_pow_p_pow_self _ n,initial,hy])
  rw [hz _ hx,hz _ untilt_zero]

scoped instance tiltDomain (p : ℕ) [Fact p.Prime] : IsDomain (Tilt p) := by
  have : Nontrivial (Tilt p) := ⟨0,1,fun he => by
    have := congrArg PreTilt.untilt he
    rw [untilt_zero,map_one] at this
    exact zero_ne_one this⟩
  have : NoZeroDivisors (Tilt p) := ⟨by
    intro a b h
    have e := congrArg PreTilt.untilt h
    rw [map_mul,untilt_zero] at e
    exact (mul_eq_zero.mp e).imp roots_zero roots_zero⟩
  exact NoZeroDivisors.to_isDomain _

/-- Divisibility in the tilt is decided by the norm of the untilt.
The compatible quotients are formed before reduction modulo p. -/
theorem tilt_dvd {x y : Tilt p} (h : ‖inc p x.untilt‖ ≤ ‖inc p y.untilt‖) : y ∣ x := by
  by_cases hy : y.untilt = 0
  · rw [hy,map_zero,norm_zero] at h
    rw [roots_zero (inc_injective ((norm_eq_zero.mp (le_antisymm h
      (norm_nonneg _))).trans (map_zero _).symm))]
    exact dvd_zero _
  let f := (reduceRoots p).symm
  let u := fun (a : Tilt p) (n : ℕ) => coeffMonoidHom (O p) p n (f a)
  have hu (a : Tilt p) (n : ℕ) : u a n ^ p ^ n = a.untilt :=
    (coeffMonoidHom_pow_p_pow_self _ n).trans (initial a)
  have huv (n : ℕ) : u y n ∣ u x n := by
    apply dvd_of_norm
    apply le_of_pow_le_pow_left₀ (pow_ne_zero n (Fact.out : p.Prime).ne_zero) (norm_nonneg _)
    rwa [← norm_pow,← norm_pow,← map_pow (inc p),← map_pow (inc p),hu,hu]
  choose q hq using huv
  have hpow (n : ℕ) : q (n+1) ^ p = q n := by
    have hn : u y n ≠ 0 := fun he => hy ((hu y n).symm.trans (by
      rw [he,zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)]))
    apply mul_left_cancel₀ hn
    have hs (a : Tilt p) : u a (n+1) ^ p = u a n := coeffMonoidHom_pow_p' _ _
    rw [← hq n, ← hs x, ← hs y, hq (n+1), mul_pow]
  refine ⟨f.symm ⟨q,hpow⟩, f.injective ?_⟩
  erw [map_mul, MulEquiv.apply_symm_apply]
  exact extMonoid fun i => hq i

end Curvy.PrimeOrders.LocalX.Periods
end
