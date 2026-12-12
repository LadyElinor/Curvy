module

public import Curvy.IndependentTowerDescent
public import Curvy.RootTowerTrace

/-! # Exact and compressed returns on the finite phase spaces

* On finite phase functions, a comparison intertwining forward pullback with
  an injective target return factors through evaluation at the origin.
  For a compatible linear family this determines all images from one vector.
* Evaluation survives refinement and exact extension at finer depth.
* With the same-depth averaged reverse operator, every linear comparison
  into a system with injective forward return vanishes on any nontrivial finite
  equivariant quotient. In the other direction the comparison vanishes if
  both source returns are surjective.

The quotient Y is a finite set of observed states. Its coefficient space is
the full space Y → ℝ. The statements concern ordinary maps of these spaces.
They do not assume that the arithmetic coefficient complex has such a map.
-/

@[expose] public section

open Function Matrix

namespace Curvy.ReturnComparison

open RootTowerOrbitTrace IndependentTowerDescent IndependentPhaseCounts

variable {Y Z : Type*}

/-- Iterating the forward map forgets everything except the value at the fixed point. -/
theorem forces_eval (g : Y → Y) (o : Y) (n : ℕ) (hc : ∀ y, g^[n] y = o)
    (q : (Y → ℝ) → Z) (U : Z → Z) (hi : Injective U)
    (h : ∀ f, q (f ∘ g) = U (q f)) (f : Y → ℝ) :
    q f = q (fun _ => f o) := by
  have it (k : ℕ) (v : Y → ℝ) : q (v ∘ g^[k]) = U^[k] (q v) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ, ← Function.comp_assoc, h, ih, iterate_succ_apply']
  apply hi.iterate n
  rw [← it, ← it]
  congr 1
  funext y
  simp [hc]

/-- For a linear comparison the image lies in the span of the image of one. -/
theorem forces_line {A : Type*} [AddCommGroup A] [Module ℝ A]
    (g : Y → Y) (o : Y) (n : ℕ) (hc : ∀ y, g^[n] y = o)
    (q : (Y → ℝ) →ₗ[ℝ] A) (U : A → A) (hi : Injective U)
    (h : ∀ f, q (f ∘ g) = U (q f)) (f : Y → ℝ) :
    q f = f o • q 1 := by
  rw [forces_eval g o n hc q U hi h f, ← map_smul]
  congr 1
  funext y
  simp

/-- Zero extension along the injective vector return from depth n to n+m. -/
def exactReverse (r n m : ℕ) : Matrix (Phase 2 r (n + m)) (Phase 2 r n) ℝ :=
  fun y x => if y = returnPhases 2 r n m x then 1 else 0

theorem exact_on_image (r n m : ℕ) (f : Phase 2 r n → ℝ) (x : Phase 2 r n) :
    (exactReverse r n m).mulVec f (returnPhases 2 r n m x) = f x := by
  simp [exactReverse, mulVec, dotProduct, ite_mul,
    (returnPhases_injective (p := 2) r n m).eq_iff]

/-- Both exact operations preserve the scalar at the origin. -/
theorem exact_preserves_eval (r n m : ℕ) (f : Phase 2 r n → ℝ) :
    (f ∘ step r n m) 0 = f 0 ∧ (exactReverse r n m).mulVec f 0 = f 0 := by
  have hz : returnPhases 2 r n m 0 = 0 := by
    funext i
    simp [returnPhases, Curvy.KummerClasses.returnDigit]
  have hf : step r n m 0 = 0 := by
    funext i
    simp [step]
  exact ⟨by simp [hf], by simpa only [hz] using exact_on_image r n m f 0⟩

/-- Lift a vector observation to the next level by forgetting the last binary digit. -/
def refineDigits (r n : ℕ) (f : Phase 2 r n → ℝ) : Phase 2 r (n+1) → ℝ :=
  fun x => f (fun i => Curvy.RootTowerTrace.forget n 1 (x i))

theorem refine_eval (r n : ℕ) (f : Phase 2 r n → ℝ) :
    refineDigits r n f 0 = f 0 := by
  have h : (fun i : Fin r => Curvy.RootTowerTrace.forget n 1 ((0 : Phase 2 r (n+1)) i)) = 0 :=
    by
      funext i
      simp
  exact congrArg f h

/-- At all depths a compatible linear comparison has the same single generating vector.
The proof only needs one positive return and injectivity of the target return. -/
theorem compatible_line {A : Type*} [AddCommGroup A] [Module ℝ A]
    (r m : ℕ) (hm : 0 < m) (q : ∀ n, (Phase 2 r n → ℝ) →ₗ[ℝ] A)
    (U : A → A) (hi : Injective U)
    (hf : ∀ n f, q n (f ∘ step r n m) = U (q n f))
    (hcompat : ∀ n f, q (n+1) (refineDigits r n f) = q n f)
    (n : ℕ) (f : Phase 2 r n → ℝ) :
    q n f = f 0 • q 0 1 := by
  have h1 (k : ℕ) : q k 1 = q 0 1 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (hcompat k 1).trans ih
  rw [forces_line _ _ n (step_collapse r n m hm) (q n) U hi (hf n) f, h1 n]

/-- Some point other than the center reaches it in a single step. -/
theorem nontrivial_preimage [Nontrivial Y] (g : Y → Y) (o : Y) (n : ℕ)
    (hc : ∀ y, g^[n] y = o) : ∃ u, u ≠ o ∧ g u = o := by
  by_contra h
  have one (u : Y) (hu : g u = o) : u = o := by
    by_contra hne
    exact h ⟨u, hne, hu⟩
  have any (k : ℕ) (u : Y) (hu : g^[k] u = o) : u = o := by
    induction k with
    | zero => exact hu
    | succ k ih =>
      rw [iterate_succ_apply'] at hu
      exact ih (one _ hu)
  obtain ⟨u, hne⟩ := exists_ne o
  exact hne (any n u (hc u))

section Compressed
variable [Fintype Y] [DecidableEq Y] [Nontrivial Y]

/-- A nonzero matrix entry from such a point to the center suffices.
Even without linearity the two intertwining conditions force a constant map. -/
theorem no_joint (g : Y → Y) (o : Y) (n : ℕ) (hc : ∀ y, g^[n] y = o)
    (B : Matrix Y Y ℝ) (hb : ∀ u, g u = o → B o u ≠ 0)
    (q : (Y → ℝ) → Z) (U V : Z → Z) (hi : Injective U)
    (hf : ∀ f, q (f ∘ g) = U (q f)) (hr : ∀ f, q (B.mulVec f) = V (q f))
    (f : Y → ℝ) : q f = q 0 := by
  obtain ⟨u, hu, hd⟩ := nontrivial_preimage g o n hc
  let v : Y → ℝ := fun y => if y = u then f o / B o u else 0
  have h0 : v o = 0 := by simp [v, Ne.symm hu]
  have hbv : B.mulVec v o = f o := by
    simp [mulVec, dotProduct, v, mul_ite]
    exact mul_div_cancel₀ _ (hb u hd)
  have hev := forces_eval g o n hc q U hi hf
  have hv : q v = q 0 := by
    rw [hev v, h0]
    rfl
  calc
    q f = q (fun _ => f o) := hev f
    _ = q (B.mulVec v) := by rw [hev (B.mulVec v), hbv]
    _ = V (q v) := hr v
    _ = V (q 0) := by rw [hv]
    _ = q 0 := by rw [← hr]; simp

/-- The orbit-weighted reverse in the draft has the required entry at every
nonzero scale c. A change of overall normalization cannot fix the obstruction. -/
theorem no_joint_on_dyadic_quotient (r n m : ℕ) (hm : 0 < m)
    (π : Phase 2 r n → Y) (g : Y → Y)
    (onto : Surjective π) (comm : Semiconj π (step r n m) g)
    (c : ℝ) (hc : c ≠ 0)
    (q : (Y → ℝ) → Z) (U V : Z → Z) (hi : Injective U)
    (hf : ∀ f, q ((quotientPullback g).mulVec f) = U (q f))
    (hr : ∀ f, q ((descendedReverse π (step r n m) c).mulVec f) = V (q f))
    (f : Y → ℝ) : q f = q 0 := by
  apply no_joint g (π 0) n _ (descendedReverse π (step r n m) c) _ q U V hi _ hr f
  · intro y
    obtain ⟨x, rfl⟩ := onto y
    rw [← comm.iterate_right n, step_collapse r n m hm]
  · intro u hu
    rw [descendedReverse_eq π (step r n m) g comm c]
    simp [weightedTranspose, quotientPullback, hu, hc, (orbitMass_pos onto u).ne',
      (orbitMass_pos onto (π 0)).ne']
  · intro v
    have ha : (quotientPullback g).mulVec v = v ∘ g := by
      funext y
      simp [mulVec, dotProduct, quotientPullback, ite_mul]
    rw [← ha, hf]

end Compressed

/-- An ordinary linear comparison from these observations to a reversible
system that respects both compressed returns must vanish. -/
theorem linear_zero_on_dyadic_quotient {A : Type*} [AddCommGroup A] [Module ℝ A]
    [Fintype Y] [DecidableEq Y] [Nontrivial Y] (r n m : ℕ) (hm : 0 < m)
    (π : Phase 2 r n → Y) (g : Y → Y)
    (onto : Surjective π) (comm : Semiconj π (step r n m) g)
    (c : ℝ) (hc : c ≠ 0)
    (q : (Y → ℝ) →ₗ[ℝ] A) (U V : A → A) (hi : Injective U)
    (hf : ∀ f, q ((quotientPullback g).mulVec f) = U (q f))
    (hr : ∀ f, q ((descendedReverse π (step r n m) c).mulVec f) = V (q f)) :
    q = 0 := by
  apply LinearMap.ext
  intro f
  exact (no_joint_on_dyadic_quotient r n m hm π g onto comm c hc q U V hi hf hr f).trans
    (map_zero q)

/-- Conversely, surjectivity in the source forces the restricted functions
to be constant under forward iteration and to vanish at a missed state
under the reverse kernel. This direction needs no linearity. -/
theorem no_joint_restriction [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    (r n m : ℕ) (hm : 0 < m) (π : Phase 2 r n → Y) (g : Y → Y)
    (onto : Surjective π) (comm : Semiconj π (step r n m) g)
    (c : ℝ) (q : Z → (Y → ℝ)) (U V : Z → Z) (hu : Surjective U) (hv : Surjective V)
    (hf : ∀ z, q (U z) = (quotientPullback g).mulVec (q z))
    (hr : ∀ z, q (V z) = (descendedReverse π (step r n m) c).mulVec (q z)) :
    ∀ z, q z = 0 := by
  have collapse (y : Y) : g^[n] y = π 0 := by
    obtain ⟨x, rfl⟩ := onto y
    rw [← comm.iterate_right n, step_collapse r n m hm]
  have miss : ∃ t, ∀ y, g y ≠ t := by
    by_contra! h
    have hs : Surjective g := h
    obtain ⟨t, ht⟩ := exists_ne (π 0)
    obtain ⟨y, rfl⟩ := hs.iterate n t
    exact ht (collapse y)
  obtain ⟨t, ht⟩ := miss
  have it (k : ℕ) (z : Z) (y : Y) : q (U^[k] z) y = q z (g^[k] y) := by
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', hf, iterate_succ_apply]
      simpa [quotientPullback, mulVec, dotProduct, ite_mul] using ih (g y)
  have same (z : Z) (y : Y) : q z y = q z t := by
    obtain ⟨w, rfl⟩ := hu.iterate n z
    rw [it, it, collapse y, collapse t]
  intro z
  obtain ⟨w, rfl⟩ := hv z
  funext y
  rw [same (V w) y, hr, descendedReverse_eq π (step r n m) g comm c]
  simp [mulVec, dotProduct, weightedTranspose, quotientPullback, ht]

end Curvy.ReturnComparison
