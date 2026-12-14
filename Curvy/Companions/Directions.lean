module

public import Curvy.Companions.Primitive

/-! Simultaneous pairwise nonparallel primitive minimizing directions. -/
@[expose] public section
namespace Curvy.ThreeSites.Triple
noncomputable section
variable (t : Triple)

def minimizes (x y : ℕ) : Prop :=
  t.transversal x y ∧ Nat.Coprime x y ∧ t.gap x y = t.step

/-- Each successive block contains a primitive minimizer. -/
lemma block (i : ℕ) :
    ∃ x y : ℕ, t.minimizes x y ∧ t.a*y = t.b*x+t.M ∧
      i * (t.a * CompanionSieve.length t.M) < x ∧
      x ≤ (i+1) * (t.a * CompanionSieve.length t.M) := by
  let L := CompanionSieve.length t.M
  obtain ⟨x,y,hx,hxa,hy,_,he⟩ := (t.spectrum t.M t.M_pos).mpr (dvd_refl _)
  have e := t.translated he (i*L)
  obtain ⟨j,hj,hg⟩ := t.primitive_shift (Nat.add_pos_left hx _) t.M_pos e
  have f := t.translated e j
  have hm := t.M_pos
  refine ⟨_,_,⟨⟨Nat.add_pos_left (Nat.add_pos_left hx _) _,
    Nat.add_pos_left (Nat.add_pos_left hy _) _,(t.determinant_iff f).mpr (dvd_refl _),
    ?_⟩,hg,by rw [t.gap_formula f,t.step_eq]⟩,f,?_,?_⟩
  · rw [f]; omega
  · change i*(t.a*L) < x+i*L*t.a+j*t.a
    rw [show i*(t.a*L) = i*L*t.a by ring]
    omega
  · have h : (j+1)*t.a ≤ L*t.a := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at h
    change x+i*L*t.a+j*t.a ≤ (i+1)*(t.a*L)
    rw [show (i+1)*(t.a*L) = i*L*t.a + L*t.a by ring]
    omega

/-- Larger first coordinate implies a strictly smaller slope at fixed
positive determinant. Thus every two of these vectors are independent. -/
lemma slope_order {x y u v : ℕ} (h : t.a*y = t.b*x+t.M)
    (k : t.a*v = t.b*u+t.M) (hxu : x < u) : x*v < u*y := by
  apply (Nat.mul_lt_mul_left t.ha).mp
  rw [mul_left_comm t.a x, mul_left_comm t.a u, h, k, mul_add, mul_add,
    show x*(t.b*u) = u*(t.b*x) by ring]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hxu t.M_pos) _

def family (X Y : ℕ → ℕ) : Prop :=
  (∀ i, t.minimizes (X i) (Y i)) ∧
  ∀ i j, i < j → X i * Y j < X j * Y i

theorem many_directions :
    ∃ X Y : ℕ → ℕ, t.family X Y ∧
      ∀ i, X i ≤ (i+1) * (t.a * CompanionSieve.length t.M) := by
  choose X Y h using t.block
  refine ⟨X,Y,⟨fun i => (h i).1,fun i j hij => ?_⟩,fun i => (h i).2.2.2⟩
  apply t.slope_order (h i).2.1 (h j).2.1
  exact lt_of_le_of_lt ((h i).2.2.2.trans (Nat.mul_le_mul_right _ hij)) (h j).2.2.1

theorem family_control (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : Triple, ∃ X Y : ℕ → ℕ, u.family X Y ∧
      ∀ i, (X i:ℝ)/u.a ≤ ((i:ℝ)+1)*(K*(u.D:ℝ)^ε) := by
  obtain ⟨K,hK,h⟩ := shift_bound ε hε
  refine ⟨K,hK,fun u => ?_⟩
  obtain ⟨X,Y,hf,hx⟩ := u.many_directions
  refine ⟨X,Y,hf,fun i => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (h u) (by positivity : 0 ≤ (i:ℝ)+1))
  rw [div_le_iff₀ (by exact_mod_cast u.ha : (0:ℝ) < u.a), mul_assoc,
    mul_comm (CompanionSieve.length u.M:ℝ)]
  exact_mod_cast hx i

/-- Allowing linear growth with the index, simultaneous control of
all second coordinates is equivalent to the original height bound. -/
theorem family_iff (ε : ℝ) (hε : 0 < ε) :
    (∃ C : ℝ, 0 < C ∧ ∀ u : Triple, (u.c:ℝ) ≤ C*(u.D:ℝ)^(1+ε)) ↔
    (∃ B : ℝ, 0 < B ∧ ∀ u : Triple, ∃ X Y : ℕ → ℕ, u.family X Y ∧
      ∀ i, (Y i:ℝ)/u.b ≤ ((i:ℝ)+1)*(B*(u.D:ℝ)^ε)) := by
  constructor
  · rintro ⟨C,hC,h⟩
    obtain ⟨K,hK,hk⟩ := family_control ε hε
    refine ⟨C+K,by positivity,fun u => ?_⟩
    obtain ⟨X,Y,hf,hx⟩ := hk u
    refine ⟨X,Y,hf,fun i => ?_⟩
    have e := (hf.1 i).2.2
    unfold gap at e
    have g := (u.scale_iff ε C).mp (h u)
    have p : 0 ≤ (i:ℝ)*(C*(u.D:ℝ)^ε) := by positivity
    linarith only [e,g,p,hx i]
  · rintro ⟨B,hB,h⟩
    apply (primitive_iff ε hε).mpr
    refine ⟨B,hB,fun u => ?_⟩
    obtain ⟨X,Y,hf,hy⟩ := h u
    obtain ⟨ht,hp,hg⟩ := hf.1 0
    exact ⟨_,_,ht,hp,hg,by simpa using hy 0⟩

end
end Curvy.ThreeSites.Triple
