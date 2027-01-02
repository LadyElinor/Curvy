import EpochPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Law.Relax
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.EnergizationClosure

/-! Retain the triangle certificate that the ordinary energization projection
forgets. Compare prices without identifying either space or gauge. -/
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Langlands Packet _root_.Filter
open scoped ENNReal _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {R R' : Arith} {S V : Space} {Q : ℕ → EpochWire R G} {T : Stage G ℝ S}
    {h : ℝ → Profile G → ℝ≥0∞} {E : (TimeGroup G → ℝ) → ℝ≥0∞}
    {p : Pack} {f : Profile G}

theorem curvyIntercept (hp : curvyPriced Q T) (he : T.Energized h E)
    (hc : Certificate T.slots.number h E) (hr : 0 < (Q p.level).bundle.rank)
    (fit : f.mass < p.size) (hj : f.Jordan) :
    intercept T.slots.number f = curvyExcess Q p f :=
  (hc.intercept_eq f hj).symm.trans (curvyExcess_eq hp he hr fit).symm

/-- The two arithmetic sources, packet labels, and fitting widths may differ. -/
theorem curvyInterceptIff {B : ℕ → EpochWire R' G} {U : Stage G ℝ V}
    {k : ℝ → Profile G → ℝ≥0∞} {D : (TimeGroup G → ℝ) → ℝ≥0∞} {q : Pack}
    (hp : curvyPriced Q T) (he : T.Energized h E) (hc : Certificate T.slots.number h E)
    (bp : curvyPriced B U) (be : U.Energized k D) (bc : Certificate U.slots.number k D)
    (hr : 0 < (Q p.level).bundle.rank) (br : 0 < (B q.level).bundle.rank)
    (fit : f.mass < p.size) (room : f.mass < q.size) (hj : f.Jordan) :
    intercept T.slots.number f = intercept U.slots.number f ↔
      curvyExcess Q p f = curvyExcess B q f := by
  rw [curvyIntercept hp he hc hr fit hj, curvyIntercept bp be bc br room hj]

/-- Recovery determines the signal energy from the Jordan restriction
alone. This does not evaluate the raw triangle supremum off that class.
Compare Law.Relax, here using the energized law directly. -/
theorem curvyRelax (he : T.Energized h E) (hc : Certificate T.slots.number h E)
    (g : Profile G) : Law.relax (intercept T.slots.number) g = E g.signal := by
  let J := intercept T.slots.number
  obtain ⟨w, fit⟩ := exists_gt g.mass
  have lim {v : ℕ → Profile G} {a : ℝ≥0∞} (j : ∀ n, (v n).Jordan)
      (hv : Profile.WTendsto v atTop g) (ha : Tendsto (J ∘ v) atTop (𝓝 a)) :
      Tendsto (h w ∘ v) atTop (𝓝 (Law.base w g + a)) := by
    refine ((Law.tendsto_base hv w).add ha).congr' ?_
    filter_upwards [hv.mass.eventually (gt_mem_nhds fit)] with n hn
    change Law.base w (v n) + J (v n) = h w (v n)
    rw [he.affine _ _ hn, energyHeight, hc.intercept_eq _ (j n)]
    rfl
  have eq : h w g = Law.base w g + E g.signal := he.affine _ _ fit
  apply le_antisymm
  · by_cases inf : E g.signal = ∞
    · rw [inf]; exact le_top
    have finite : h w g ≠ ∞ := by rw [eq]; exact ENNReal.add_ne_top.mpr ⟨Law.base_ne, inf⟩
    obtain ⟨B,v,hB,hv,j,hv',price,_⟩ := he.recover w g fit finite
    obtain ⟨a,φ,hφ,ha⟩ := CompactSpace.tendsto_subseq (J ∘ v)
    have wt := Profile.WTendsto.of_bound (hv'.comp hφ.tendsto_atTop) hB
      (.of_forall fun n => hv (φ n))
    have ja : ∀ n, ((v ∘ φ) n).Jordan := fun n => j (φ n)
    have e := tendsto_nhds_unique (price.comp hφ.tendsto_atTop) (lim ja wt ha)
    have ea : E g.signal = a :=
      (ENNReal.add_right_inj Law.base_ne).mp (eq.symm.trans e)
    rw [ea]
    exact Law.relax_le ⟨v ∘ φ, ja, wt, ha⟩
  · refine le_iInf₂ fun a cost => ?_
    obtain ⟨v,j,hv,ha⟩ := cost
    have lower : h w g ≤ Law.base w g + a :=
      (he.lsc w).isClosed_epigraph.mem_of_tendsto (hv.tendsto.prodMk_nhds (lim j hv ha))
        (.of_forall fun n => show h w (v n) ≤ _ from le_rfl)
    exact (ENNReal.add_le_add_iff_left Law.base_ne).mp (eq.ge.trans lower)

#print axioms curvyRelax

variable [T2Space G] [SecondCountableTopology G] [R.Ambient]
    {P : PrimePlaces R} {m : PrimeMotion P G}

/-- Use the actual two closures. The motion and the whole good wire family
remain inputs. One space works for all admissible levels and profiles. -/
theorem curvyCertified (hm : m.Valid) (hh : m.Horizon)
    (Q : ℕ → EpochWire R G) (hq : ∀ n, (Q n).Good m (levelWidth n)) :
    ∃ (S : Space) (T : Stage G ℝ S), ∃ h E,
      T.Indisc ∧ curvyPriced Q T ∧ T.Energized h E ∧ Certificate T.slots.number h E ∧
      ∀ (p : Pack) (f : Profile G), f.mass < p.size →
        Law.relax (intercept T.slots.number) f = curvyExcess Q p f ∧
        (f.Jordan → intercept T.slots.number f = curvyExcess Q p f) ∧
        ∀ (q : Pack) (i : ℝ) (b : MP G ℝ), (∀ j ∈ b.support, j < i) →
          f.mass < q.size - b.mass →
          ENNReal.ofReal q.size * T.gauge i (T.slot q (b + Finsupp.single i f)) -
            ENNReal.ofReal ((q.size - b.mass - f.mass) * f.moment) = curvyExcess Q p f := by
  obtain ⟨S,T,hi,hp⟩ := epochTheory.stage hm hh Q hq
  obtain ⟨h,E,he,hc⟩ := certification.certify T hi
  refine ⟨S,T,h,E,hi,hp,he,hc,?_⟩
  intro p f fit
  have hr := (hq p.level).rank_pos
  refine ⟨(curvyRelax he hc f).trans (curvyExcess_eq (Q := Q) hp he hr fit).symm, ?_⟩
  exact ⟨curvyIntercept (Q := Q) hp he hc hr fit, curvyHistory (Q := Q) hp he hr fit⟩

#print axioms curvyIntercept
#print axioms curvyInterceptIff
#print axioms curvyCertified
end OAI.NumberTheory.Langlands.ArithmeticIntersections
