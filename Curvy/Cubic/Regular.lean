module

public import Curvy.Cubic.Products
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Curvy.Cubic.Galois
public import Mathlib.LinearAlgebra.Determinant

/-! # The regular action of the cubic splitting group
One change of basis works for every group element. It also identifies
the inertia invariants when the RankTwo.two coinciding roots are labelled first.
-/

@[expose] public section
namespace Curvy.CubicField.Regular
open Matrix Frobenius Frobenius.RankTwo NumberField Polynomial Ideal
noncomputable section

abbrev Carrier := S₃ → ℂ
abbrev V := Fin 2 → ℂ
abbrev Blocks := ℂ × ℂ × V × V

def eps (g : S₃) : ℂ := (standard g).det

private theorem cases_six : ∀ g : S₃, g = 1 ∨ g = RankTwo.two ∨ g = RankTwo.three ∨
    g = RankTwo.three * RankTwo.three ∨ g = RankTwo.three * RankTwo.two ∨ g = RankTwo.two * RankTwo.three := by decide

theorem eps_sign (g : S₃) : eps g = ((Equiv.Perm.sign g : ℤˣ) : ℤ) := by
  have s : Equiv.Perm.sign RankTwo.two = -1 := Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)
  have t : Equiv.Perm.sign RankTwo.three = 1 := by
    rw [RankTwo.three, map_mul, s, Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
    simp
  rcases cases_six g with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [eps, map_mul, s, t, det_mul, at_two, at_three, det_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]

def shift (g : S₃) : Module.End ℂ Carrier where
  toFun f h := f (g⁻¹ * h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Left regular representation, in the coordinates of galoisEquiv. -/
def regular : S₃ →* Module.End ℂ Carrier where
  toFun := shift
  map_one' := by
    apply LinearMap.ext
    intro f
    funext h
    simp [shift]
  map_mul' g k := by
    apply LinearMap.ext
    intro f
    funext h
    simp [shift, mul_assoc]

def block (g : S₃) : Module.End ℂ Blocks :=
  LinearMap.prodMap LinearMap.id (LinearMap.prodMap (eps g • LinearMap.id)
    (LinearMap.prodMap (standard g).toLin' (standard g).toLin'))

def column (g : S₃) : Blocks :=
  (1, eps g, fun i => standard g i 0, fun i => standard g i 1)

theorem block_column (g h : S₃) : block g (column h) = column (g*h) := by
  simp [block, column, eps, map_mul, det_mul]
  constructor <;> funext i <;> simp [mulVec, dotProduct, Matrix.mul_apply]

def transform : Carrier →ₗ[ℂ] Blocks where
  toFun f := ∑ g, f g • column g
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, mul_smul]

theorem intertwine (g : S₃) (f : Carrier) :
    transform (shift g f) = block g (transform f) := by
  change ∑ h, f (g⁻¹*h) • column h = block g (∑ h, f h • column h)
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun h => f (g⁻¹*h) • column h)]
  simp [map_sum, block_column]

/-- Trivial plus sign plus twice the trace of the standard block. -/
def read : Blocks →ₗ[ℂ] ℂ where
  toFun v := v.1 + v.2.1 + 2 * (v.2.2.1 0 + v.2.2.2 1)
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

theorem read_column (g : S₃) : read (column g) = if g = 1 then 6 else 0 := by
  rcases cases_six g with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [read, column, eps, map_mul, at_two, at_three, det_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, show RankTwo.two ≠ 1 by decide, show RankTwo.three ≠ 1 by decide,
      show RankTwo.three * RankTwo.three ≠ 1 by decide, show RankTwo.three * RankTwo.two ≠ 1 by decide,
      show RankTwo.two * RankTwo.three ≠ 1 by decide]

theorem extract (f : Carrier) (g : S₃) :
    read (block g⁻¹ (transform f)) = f g * 6 := by
  rw [← intertwine]
  change read (∑ h, shift g⁻¹ f h • column h) = _
  simp [map_sum, read_column, mul_ite, shift]

theorem bijective : Function.Bijective transform := by
  have inj : Function.Injective transform := by
    intro f k h
    funext g
    apply mul_right_cancel₀ (by norm_num : (6 : ℂ) ≠ 0)
    rw [← extract, ← extract, h]
  have dim : Module.finrank ℂ Carrier = Module.finrank ℂ Blocks := by
    simp [Carrier, Blocks, V, Module.finrank_prod, Fintype.card_perm]
    decide
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩

def fourier : Carrier ≃ₗ[ℂ] Blocks := LinearEquiv.ofBijective transform bijective

theorem decompose (g : S₃) (f : Carrier) :
    fourier (shift g f) = block g (fourier f) := intertwine g f

def pencil (g : S₃) (X : ℂ) : Module.End ℂ Blocks :=
  let A := (1 - X • standard g : Mat).toLin'
  LinearMap.prodMap ((1-X) • LinearMap.id) (LinearMap.prodMap
    ((1-X*eps g) • LinearMap.id) (LinearMap.prodMap A A))

theorem pencil_apply (g : S₃) (X : ℂ) (v : Blocks) :
    pencil g X v = v - X • block g v := by
  rcases v with ⟨a,b,c,d⟩
  simp [pencil, block, sub_mul, mul_assoc]

theorem determinant (g : S₃) (X : ℂ) :
    LinearMap.det (LinearMap.id - X • shift g) =
      (1-X) * (1-X*eps g) * (1 - X • standard g : Mat).det ^ 2 := by
  have hc : fourier.toLinearMap ∘ₗ (LinearMap.id - X • shift g) ∘ₗ
      fourier.symm.toLinearMap = pencil g X := by
    apply LinearMap.ext
    intro v
    simp [pencil_apply, decompose]
  rw [← LinearMap.det_conj _ fourier, hc]
  simp only [pencil, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id,
    LinearMap.det_toLin', Module.finrank_self]
  ring

theorem good (p : Nat.Primes) (hp : p.val ≠ 229) (X : ℂ) :
    LinearMap.det (LinearMap.id - X • shift (permutation p)) =
      (1-X) * (1-X*eps (permutation p)) * euler p X ^ 2 := by
  have hm : main.frob p = some (permutation p) := ite_eq_right hp
  rw [determinant, (at_good p hp).2, Circle.euler, Circle.localMatrix, hm]
  rfl

/-- Coordinates for the three surviving lines in an adapted root basis. -/
def embed : (Fin 3 → ℂ) →ₗ[ℂ] Blocks where
  toFun u := (u 0, 0, fun _ => u 1, fun _ => u 2)
  map_add' _ _ := by simp [funext_iff]
  map_smul' _ _ := by simp [funext_iff]

def inclusion : (Fin 3 → ℂ) →ₗ[ℂ] Carrier :=
  fourier.symm.toLinearMap.comp embed

theorem inclusion_injective : Function.Injective inclusion := by
  intro u v h
  have e : embed u = embed v := fourier.symm.injective h
  simp [embed] at e
  funext i
  fin_cases i
  · exact e.1
  · exact congrFun e.2.1 0
  · exact congrFun e.2.2 0

private theorem fixed_swap (v : Blocks) :
    block swap v = v ↔ v ∈ LinearMap.range embed := by
  rcases v with ⟨a,b,c,d⟩
  have char : eps swap = -1 := by
    norm_num [eps, show swap = RankTwo.two from rfl, at_two, det_fin_two]
  constructor
  · intro h
    have hb : -b = b := by
      simpa [block, char] using congrArg (fun v : Blocks => v.2.1) h
    have hc : c 0 = c 1 := by
      simpa [block, show swap = RankTwo.two from rfl, at_two, mulVec, dotProduct,
        Fin.sum_univ_two] using congrArg (fun v : Blocks => v.2.2.1 1) h
    have hd : d 0 = d 1 := by
      simpa [block, show swap = RankTwo.two from rfl, at_two, mulVec, dotProduct,
        Fin.sum_univ_two] using congrArg (fun v : Blocks => v.2.2.2 1) h
    have hz : b = 0 := by linear_combination -hb / 2
    refine ⟨![a, c 0, d 0], ?_⟩
    simp [embed, hz]
    constructor <;> funext i <;> fin_cases i <;> simp [hc,hd]
  · rintro ⟨u,h⟩
    rw [← h]
    simp [embed, block, show swap = RankTwo.two from rfl, at_two]
    constructor <;> funext i <;> fin_cases i <;> simp <;> rfl

variable (P : Place L 229) {b : S₃}

/-- Exactly the inertia invariants, for every adapted labelling. -/
theorem fixed_iff (hb : P.Adapted roots b) (f : Carrier) :
    (∀ τ ∈ P.Q.inertia Gal(L/ℚ), shift (roots.inBasis b τ) f = f) ↔
      f ∈ LinearMap.range inclusion := by
  constructor
  · intro h
    obtain ⟨τ,hτ,he⟩ := P.inertia_swap roots hb
    have hh := congrArg fourier (h τ hτ)
    rw [decompose, he, fixed_swap] at hh
    obtain ⟨u,hu⟩ := hh
    exact ⟨u, by simp [inclusion, hu]⟩
  · rintro ⟨u,rfl⟩ τ hτ
    rcases P.stabilizer_class roots hb (Ideal.inertia_le_stabilizer _ hτ) with h|h
    · rw [h]
      funext i
      simp [shift]
    · apply fourier.injective
      rw [decompose, h, fixed_swap]
      exact ⟨u, by simp [inclusion]⟩

/-- The actual lift acts as identity in the three invariant coordinates. -/
theorem restricted (hb : P.Adapted roots b) {σ : Gal(L/ℚ)}
    (hσ : IsArithFrobAt ℤ σ P.Q) (u : Fin 3 → ℂ) :
    shift (roots.inBasis b σ) (inclusion u) = inclusion u := by
  apply (fixed_iff P hb _).mpr ⟨u,rfl⟩ σ
  rw [← P.decomposition_eq_inertia roots]
  exact hσ.mem_stabilizer

theorem ramified (X : ℂ) :
    LinearMap.det ((1-X) • (LinearMap.id : Module.End ℂ (Fin 3 → ℂ))) =
      (1-X) * euler bad X ^ 2 := by
  rw [at_229.2, LinearMap.det_smul, LinearMap.det_id, Module.finrank_pi, Fintype.card_fin]
  ring


/-- The sign line has no inertia invariants at 229. -/
def signCircle : Circle S₃ (Fin 1) where
  rep := {
    toFun g := eps g • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    map_one' := by simp [eps]
    map_mul' g h := by
      simp [eps, map_mul, det_mul, mul_smul]
      exact smul_comm _ _ _ }
  frob := main.frob

/-- At 229 use the coordinates proved exact by fixed_iff and restricted. -/
def regularEuler (p : Nat.Primes) (X : ℂ) : ℂ :=
  if p.val = 229 then
    LinearMap.det ((1-X) • (LinearMap.id : Module.End ℂ (Fin 3 → ℂ)))
  else LinearMap.det (LinearMap.id - X • shift (permutation p))

theorem local_factor (p : Nat.Primes) (X : ℂ) :
    regularEuler p X = (1-X) * signCircle.euler p X * euler p X ^ 2 := by
  by_cases hp : p.val = 229
  · have h : signCircle.frob p = none := ite_eq_left hp
    rw [regularEuler, ite_eq_left hp, signCircle.omitted_euler p h, mul_one,
      show p = bad from Subtype.ext hp, ramified]
  · have h : signCircle.frob p = some (permutation p) := ite_eq_right hp
    rw [regularEuler, ite_eq_right hp, good p hp, Circle.euler, Circle.localMatrix, h,
      Option.elim_some, det_fin_one]
    simp [signCircle]

/-- The product is defined from regular operators. Its right-half-plane
factorization needs neither split reciprocity nor analytic continuation. -/
theorem regular_product (D : Descent.Levels) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (regularEuler p ((p.val : ℂ)^(-s)))⁻¹)
      (riemannZeta s * (∏' p, signCircle.rightFactor p (D p) s) * right D s ^ 2) := by
  have h := ((riemannZeta_eulerProduct_hasProd hs).mul
    (signCircle.right_product D hs).1.hasProd).mul ((factors D hs).mul (factors D hs))
  simpa only [local_factor, Circle.rightFactor, Circle.det_right, pow_two, mul_inv] using h

end
end Curvy.CubicField.Regular
