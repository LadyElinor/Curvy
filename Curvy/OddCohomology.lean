module

public import Curvy.ArithmeticSpecialization

/-! # One-cocycles for commuting power differences

Use the ordinary algebraic Koszul cochains. Cochains of degree one
are products, even with infinitely many generators. A fixed point in
every collar detects non-boundaries without any averaging or measure.
-/

@[expose] public section

namespace Curvy.OddCohomology

variable {I K V : Type*} [AddCommGroup V] [Module ℚ V]
variable (δ : I → Module.End ℚ V)

/-- Here δ p is pullback by the p-th power minus the identity. -/
def cycles : Submodule ℚ (I → V) where
  carrier := {z | ∀ p q, δ p (z q) = δ q (z p)}
  zero_mem' := by intro p q; simp
  add_mem' := by
    intro x y hx hy p q
    simp only [Pi.add_apply, map_add, hx p q, hy p q]
  smul_mem' := by
    intro c x hx p q
    simp only [Pi.smul_apply, map_smul, hx p q]

variable (hc : ∀ p q x, δ p (δ q x) = δ q (δ p x))

include hc in
theorem d_squared_zero (x : V) : (fun p => δ p x) ∈ cycles δ :=
  fun p q => hc p q x

/-- The degree-zero differential with target restricted to the cycles. -/
def dZero : V →ₗ[ℚ] cycles δ where
  toFun x := ⟨fun p => δ p x, d_squared_zero δ hc x⟩
  map_add' x y := Subtype.ext (funext (fun p => map_add (δ p) x y))
  map_smul' c x := Subtype.ext (funext (fun p => map_smul (δ p) c x))

def boundaries := LinearMap.range (dZero δ hc)

abbrev H1 := ↥(cycles δ) ⧸ boundaries δ hc

/-- Put arbitrary rational multiples of one fixed sector into the
selected positions. Outside the witness family the components are zero. -/
noncomputable def witnessCycles (E : V) (he : ∀ p, δ p E = 0) (q : K → I) :
    (K → ℚ) →ₗ[ℚ] cycles δ where
  toFun b := ⟨fun p => Function.extend q b 0 p • E, by
    intro p r
    simp only [map_smul, he, smul_zero]⟩
  map_add' b c := by
    classical
    apply Subtype.ext
    funext p
    change Function.extend q (b+c) 0 p • E =
      Function.extend q b 0 p • E + Function.extend q c 0 p • E
    simp only [Function.extend_def]
    split <;> simp [add_smul]
  map_smul' c b := by
    classical
    apply Subtype.ext
    funext p
    change Function.extend q (c • b) 0 p • E = c • (Function.extend q b 0 p • E)
    simp only [Function.extend_def]
    split <;> simp [smul_smul]

noncomputable def witnessClasses (E : V) (he : ∀ p, δ p E = 0) (q : K → I) :
    (K → ℚ) →ₗ[ℚ] H1 δ hc :=
  (boundaries δ hc).mkQ.comp (witnessCycles δ E he q)

/-- A witness for each coordinate embeds the full product in H¹. -/
theorem witnessClasses_injective (E : V) (he : ∀ p, δ p E = 0)
    (q : K → I) (hq : Function.Injective q)
    (test : ∀ k x (c : ℚ), δ (q k) x = c • E → c = 0) :
    Function.Injective (witnessClasses δ hc E he q) := by
  intro b c h
  have hd := (Submodule.Quotient.eq (boundaries δ hc)
    (x := witnessCycles δ E he q b) (y := witnessCycles δ E he q c)).mp h
  obtain ⟨x, hx⟩ := hd
  funext k
  apply sub_eq_zero.mp
  apply test k x
  have hx' : δ (q k) x = (witnessCycles δ E he q b - witnessCycles δ E he q c).val (q k) :=
    congrFun (congrArg Subtype.val hx) (q k)
  rw [hx', sub_smul]
  change Function.extend q b 0 (q k) • E - Function.extend q c 0 (q k) • E = _
  rw [hq.extend_apply, hq.extend_apply]

open Filter ArithmeticSpecialization

/-- The test uses a possibly different fixed point in each neighborhood.
Even arbitrary (not necessarily locally constant) germ primitives are excluded. -/
theorem fixed_point_test {X : Type*} (L : Filter X) (ord : X → ℕ) (i : ℕ)
    (D : X → X) (hd : Tendsto D L L)
    (seen : ∀ U ∈ L, ∃ x ∈ U, D x = x ∧ ord x = 3^(i+1))
    (g : Germ L ℚ) (c : ℚ)
    (h : g.compTendsto D hd - g = c • germMap L (sector ord i)) : c = 0 := by
  induction g using Germ.inductionOn with
  | _ f =>
    have he : (f ∘ D - f) =ᶠ[L] (c • sector ord i) := Germ.coe_eq.mp h
    obtain ⟨x, hx, hdx, ho⟩ := seen _ he
    change f (D x) - f x = c * sector ord i x at hx
    simpa [hdx, sector, ho] using hx.symm

/-- If the test holds before removing the forward transients, it holds
in the quotient. Commutation and forward invariance of E suffice. -/
theorem test_after_transients (D F : Module.End ℚ V)
    (comm : ∀ x, F (D x) = D (F x)) (E : V) (hE : F E = E)
    (test : ∀ x (c : ℚ), D x = c • E → c = 0)
    (x : V) (c : ℚ) (h : D x - c • E ∈ ReversibleQuotient.transient F) :
    c = 0 := by
  obtain ⟨n, hn⟩ := h
  have hcomm : Function.Semiconj D F F := fun y => (comm y).symm
  rw [map_sub, map_smul, pow_apply_eq_iterate, pow_apply_eq_iterate,
    ← hcomm.iterate_right n, Function.iterate_fixed hE] at hn
  exact test _ c (sub_eq_zero.mp hn)

end Curvy.OddCohomology
