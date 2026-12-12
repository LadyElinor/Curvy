module

public import Curvy.ResidualCompletion
public import Curvy.OddCohomology
public import Curvy.PrimitiveAverage

/-! # Comparing invariant coefficients before and after completion

Odd powers collapse a finite observation to its value at the trivial
character. On all admissible locally constant functions, an unbounded
kernel height has constant increment one under the matching prime.
-/

@[expose] public section

namespace Curvy.CoefficientComparison

variable {V W I : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The endpoint quotient is universal among comparisons that make each
power injective and preserve the normalized scalar direction. -/
theorem universal_scalar (F : I → Module.End ℚ V) (one : V) (ε : V →ₗ[ℚ] ℚ)
    (collapse : ∀ v, ∃ i, F i v = ε v • one) (fix : ∀ i, F i one = one)
    (J : I → Module.End ℚ W) (inj : ∀ i, Function.Injective (J i))
    (q : V →ₗ[ℚ] W) (inter : ∀ i v, q (F i v) = J i (q v)) (v : V) :
    q v = ε v • q one := by
  obtain ⟨i,hi⟩ := collapse v
  apply inj i
  rw [← inter, hi, map_smul, map_smul, ← inter, fix]

/-- At a finite level the unique normalized invariant functional is
evaluation at zero. The positive odd power N realizes zero at level N. -/
theorem unique_finite_functional {n : ℕ} (hn : Odd n)
    (L : (ZMod n → ℚ) →ₗ[ℚ] ℚ) (h1 : L (fun _ => 1) = 1)
    (hF : ∀ (k : ℕ), 0 < k → Odd k → ∀ f, L (ResidualCompletion.power (k : ZMod n) f) = L f)
    (f : ZMod n → ℚ) : L f = f 0 := by
  have hpos : 0 < n := by obtain ⟨u,hu⟩ := hn; omega
  rw [← hF n hpos hn, ZMod.natCast_self]
  have h : ResidualCompletion.power 0 f = f 0 • (fun _ => (1 : ℚ)) := by
    funext x
    simp [ResidualCompletion.power]
  rw [h, map_smul, h1, smul_eq_mul, mul_one]

/-- Invariance under a single power forces every invariant functional
to kill a constant that is the increment of a kernel height. -/
theorem height_obstruction (F : Module.End ℚ V) (one height : V) (hh : F height - height = one)
    (L : V →ₗ[ℚ] ℚ) (hF : ∀ v, L (F v) = L v) : L one = 0 := by
  rw [← hh, map_sub, hF, sub_self]

/-- Restriction of finite-observation functions into all locally constant
functions admits no odd-equivariant linear retraction preserving the unit. -/
theorem no_retraction (F : Module.End ℚ V) (G : Module.End ℚ W)
    (one height : V) (hh : F height - height = one) (u : W) (ε : W →ₗ[ℚ] ℚ)
    (eu : ε u = 1) (eG : ∀ w, ε (G w) = ε w) :
    ¬ ∃ r : V →ₗ[ℚ] W, r one = u ∧ ∀ v, r (F v) = G (r v) := by
  rintro ⟨r, hu, h⟩
  have hz := height_obstruction F one height hh (ε.comp r) (fun v => by
    simp only [LinearMap.comp_apply,h,eG])
  simp [hu,eu] at hz

/-- For discrete odd-power descent, the endpoint also splits all scalar
one-cocycles into the actual degree-one quotient. -/
theorem discrete_product (δ : I → Module.End ℚ V) (hc : ∀ p q x, δ p (δ q x) = δ q (δ p x))
    (u : V) (hu : ∀ i, δ i u = 0) (ε : V →ₗ[ℚ] ℚ) (eu : ε u = 1)
    (inv : ∀ i v, ε (δ i v) = 0) :
    Function.Injective (OddCohomology.witnessClasses δ hc u hu id) := by
  apply OddCohomology.witnessClasses_injective δ hc u hu id Function.injective_id
  intro i v c he
  have := congrArg ε he
  simpa [inv,eu] using this.symm

/-- One finite cylinder separates the two normalizations. On the test
for a character trivial on the cyclic subgroup, endpoint evaluation is
one and the primitive mean is zero. -/
theorem distinct_normalizations {n : ℕ} [NeZero n] (hn : 1 < n) :
    let f : ZMod n → ℚ := fun x => if x = 0 then 1 else 0
    f 0 = 1 ∧ PrimitiveAverage.mean (ZMod n)ˣ (fun u => f u.val) = 0 := by
  have : Fact (1 < n) := ⟨hn⟩
  dsimp only
  refine ⟨by simp, ?_⟩
  simp [PrimitiveAverage.mean_apply, Units.ne_zero]

end Curvy.CoefficientComparison
