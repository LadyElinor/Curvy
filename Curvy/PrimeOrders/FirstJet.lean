module

public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.Tactic.Ring

/-! # Splitting a principal first-order thickening

Formal smoothness splits the residue map modulo q². The coefficient of q
is relative to that section and has no assumed continuity.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Periods

variable {A K R : Type*} [CommRing A] [IsDomain A] [Field K] [CommRing R]
    [Algebra R A] [Algebra R K]

/-- A coefficient on the first neighbourhood of the principal kernel.
The last field specifies the expansion in the chosen splitting. -/
structure FirstJet (f : A →ₐ[R] K) (q : A) where
  σ : K →ₐ[R] A ⧸ Ideal.span {q^2}
  D : A →+ K
  unit : D q = 1
  scalar (r : R) : D (algebraMap R A r) = 0
  product (x y : A) : D (x*y) = f x * D y + f y * D x
  expansion (x : A) : Ideal.Quotient.mk (Ideal.span {q^2}) x =
    σ (f x) + Ideal.Quotient.mk (Ideal.span {q^2}) q * σ (D x)

theorem firstJet_nonempty [Algebra.FormallySmooth R K] (f : A →ₐ[R] K) (q : A)
    (hq : q ≠ 0) (surj : Function.Surjective f) (ker : ∀ x, f x = 0 ↔ q ∣ x) :
    Nonempty (FirstJet f q) := by
  let I := Ideal.span {q^2}
  let Q := Ideal.Quotient.mkₐ R I
  have hf : f q = 0 := (ker q).mpr dvd_rfl
  let g : A ⧸ I →ₐ[R] K := Ideal.Quotient.liftₐ I f (by
    intro a ha
    exact (ker a).mpr ((dvd_pow_self q (by decide : 2 ≠ 0)).trans
      (Ideal.mem_span_singleton.mp ha)))
  have comp (x : A) : g (Q x) = f x := rfl
  have hg : Function.Surjective g := fun z => by
    obtain ⟨a,ha⟩ := surj z
    exact ⟨Q a,(comp a).trans ha⟩
  have hq2 : Q q ^ 2 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have div (a : A ⧸ I) (ha : g a = 0) : ∃ b : A, a = Q q * Q b := by
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mkₐ_surjective R I a
    obtain ⟨b,rfl⟩ := (ker u).mp ha
    exact ⟨b,map_mul Q _ _⟩
  have hn : IsNilpotent (RingHom.ker g) := by
    refine ⟨2,by rw [sq]; apply le_bot_iff.mp; apply Ideal.mul_le.mpr; intro a ha b hb
                 obtain ⟨u,rfl⟩ := div a ha
                 obtain ⟨v,rfl⟩ := div b hb
                 rw [Ideal.mem_bot,mul_mul_mul_comm,← sq,hq2,zero_mul]⟩
  let σ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R K) g hg hn
  have sec (z : K) : g (σ z) = z :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R K) g hg hn z
  have ex (x : A) : ∃ b : A, Q x - σ (f x) = Q q * Q b :=
    div _ (by rw [map_sub,comp,sec,sub_self])
  choose b hb using ex
  let d (x : A) := f (b x)
  have unique (x y : A) (h : Q x - σ (f x) = Q q * Q y) : d x = f y := by
    have e := (hb x).symm.trans h
    rw [← map_mul,← map_mul] at e
    have hd : q^2 ∣ q*b x - q*y := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
    obtain ⟨z,hz⟩ := hd
    rw [← mul_sub,sq,mul_assoc] at hz
    exact sub_eq_zero.mp ((map_sub f _ _).symm.trans
      ((ker _).mpr ⟨z,mul_left_cancel₀ hq hz⟩))
  have dd (x : A) : Q x - σ (f x) = Q q * σ (d x) := by
    obtain ⟨v,hv⟩ := div (Q (b x)-σ (d x)) (by rw [map_sub,comp,sec]; exact sub_self _)
    rw [hb]
    have e := congrArg (Q q * ·) hv
    rw [mul_sub,← mul_assoc,← sq,hq2,zero_mul] at e
    exact sub_eq_zero.mp e
  have add (x y : A) : d (x+y) = d x+d y := by
    refine (unique _ (b x+b y) ?_).trans (map_add f _ _)
    rw [map_add,map_add,map_add,map_add,mul_add,← hb,← hb]
    ring
  have zero : d 0 = 0 := by
    have h := add 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  refine ⟨σ,{ toFun := d, map_zero' := zero, map_add' := add },?_,?_,?_,fun x => sub_eq_iff_eq_add'.mp (dd x)⟩
  · exact (unique q 1 (by rw [hf,map_zero,sub_zero,map_one,mul_one])).trans (map_one f)
  · intro r
    exact (unique (algebraMap R A r) 0 (by rw [f.commutes,Q.commutes,σ.commutes,sub_self,map_zero,mul_zero])).trans
      (map_zero f)
  · intro x y
    change d (x*y) = f x * f (b y) + f y * f (b x)
    refine (unique _ (x*b y + y*b x) ?_).trans (by rw [map_add,map_mul,map_mul])
    rw [map_mul,map_mul,map_mul,map_add,map_mul,map_mul,
      show σ (f x) = Q x - Q q * Q (b x) by rw [← hb,sub_sub_cancel],
      show σ (f y) = Q y - Q q * Q (b y) by rw [← hb,sub_sub_cancel]]
    calc
      _ = Q q * (Q x * Q (b y) + Q y * Q (b x)) - Q q ^ 2 * (Q (b x) * Q (b y)) := by ring
      _ = _ := by rw [hq2,zero_mul,sub_zero]

end Curvy.PrimeOrders.LocalX.Periods
end
