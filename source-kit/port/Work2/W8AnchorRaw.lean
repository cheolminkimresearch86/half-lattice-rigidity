module

public import Work2.W8Anchor

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Work2.Model

variable {Ω : Type*} [MeasurableSpace Ω]

def rawAnchorLaw (P : Measure Ω) (X : Ω → Config) : Measure (ℝ × ℝ) :=
  (tupleAnchorLaw P X 1 true).map (Prod.map id (fun v : Coordinates 1 => v 0))

def factorialPairReduced (P : Measure Ω) (X : Ω → Config) : Measure ℝ :=
  (factorialReduced P X 1).map (fun v => v 0)

variable {P : Measure Ω} {X : Ω → Config}

theorem lintegral_rawAnchorLaw (hX : Measurable X) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂rawAnchorLaw P X =
      ∫⁻ ω, ∑' l : (X ω).Label × (X ω).Label, f (l.1.1,l.2.1-l.1.1) ∂P := by
  have hK : Measurable (fun ω => (X ω).sampleAnchor 1 true) := (Config.measurable_sampleAnchor 1 true).comp hX
  have hg : Measurable (fun z : ℝ × Coordinates 1 => f (Prod.map id (fun v => v 0) z)) :=
    hf.comp (measurable_id.prodMap (measurable_pi_apply 0))
  rw [rawAnchorLaw, lintegral_map hf (measurable_id.prodMap (measurable_pi_apply 0)), tupleAnchorLaw,
    Measure.lintegral_bind hK.aemeasurable hg.aemeasurable]
  apply lintegral_congr
  intro ω
  simp only [Config.sampleAnchor, ↓reduceIte, lintegral_sum_measure, lintegral_dirac]
  exact (finTwoArrowEquiv (X ω).Label).tsum_eq (fun l => f (l.1.1,l.2.1-l.1.1))

theorem ordinaryReduced_eq_rawPair (hX : Measurable X) :
    (unitSlice (tupleAnchorLaw P X 1 true)).map (fun v => v 0) = reducedPairMeasure P X := by
  classical
  ext s hs
  have hM : Measurable (fun ω => (X ω).rawPairMeasure) := Config.measurable_rawPairMeasure.comp hX
  rw [Measure.map_apply (measurable_pi_apply 0) hs, unitSlice_apply _ ((measurable_pi_apply 0) hs),
    tupleAnchorLaw_apply hX _ _ (measurableSet_Ico.prod ((measurable_pi_apply 0) hs)),
    reducedPairMeasure, Measure.bind_apply hs hM.aemeasurable]
  apply lintegral_congr
  intro ω
  rw [Config.sampleAnchor_apply _ _ _ (measurableSet_Ico.prod ((measurable_pi_apply 0) hs)),
    Config.rawPairMeasure_apply _ hs]
  simp only [↓reduceIte, Config.rawPairs]
  rw [← (finTwoArrowEquiv (X ω).Label).tsum_eq]
  apply tsum_congr
  intro l
  change (Ico 0 1 ×ˢ ((fun v : Coordinates 1 => v 0) ⁻¹' s)).indicator 1
      (anchorChart (fun i => (l i).1)) = if (l 0).1 ∈ Ico 0 1 ∧ (l 1).1-(l 0).1 ∈ s then 1 else 0
  unfold Set.indicator
  split_ifs <;> first | rfl | contradiction

theorem rawAnchorLaw_eq_prod (hX : Measurable X) (hst : Stationary P X) (hm : LocalMoment P X 2) :
    rawAnchorLaw P X = volume.prod (reducedPairMeasure P X) := by
  letI := tupleAnchorLaw_finiteOnCompacts hX 1 true hm
  letI := finiteOnCompacts_unitSlice (tupleAnchorLaw P X 1 true)
  rw [rawAnchorLaw, tupleAnchorLaw_eq_prod hX hst 1 true hm, ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply 0),
    Measure.map_id, ordinaryReduced_eq_rawPair hX]

theorem finiteOnCompacts_scalarGap (μ : Measure (Coordinates 1)) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (μ.map (fun v => v 0)) := by
  constructor
  intro K hK
  rw [Measure.map_apply (measurable_pi_apply 0) hK.measurableSet]
  have eq : (fun v : Coordinates 1 => v 0) ⁻¹' K = (fun x : ℝ => fun _ : Fin 1 => x) '' K := by
    ext v
    constructor
    · intro h
      exact ⟨v 0,h,funext fun i => congrArg v (Subsingleton.elim 0 i)⟩
    · rintro ⟨x,h,rfl⟩
      exact h
  rw [eq]
  exact (hK.image (continuous_pi fun _ => continuous_id)).measure_lt_top

theorem finiteOnCompacts_reducedPairMeasure (hX : Measurable X) (hm : LocalMoment P X 2) :
    IsFiniteMeasureOnCompacts (reducedPairMeasure P X) := by
  letI := tupleAnchorLaw_finiteOnCompacts hX 1 true hm
  letI := finiteOnCompacts_unitSlice (tupleAnchorLaw P X 1 true)
  rw [← ordinaryReduced_eq_rawPair hX]
  exact finiteOnCompacts_scalarGap _

theorem finiteOnCompacts_factorialPairReduced (hX : Measurable X) (hm : LocalMoment P X 2) :
    IsFiniteMeasureOnCompacts (factorialPairReduced P X) := by
  letI := tupleAnchorLaw_finiteOnCompacts hX 1 false hm
  letI : IsFiniteMeasureOnCompacts (factorialReduced P X 1) := finiteOnCompacts_unitSlice _
  exact finiteOnCompacts_scalarGap _

#print axioms lintegral_rawAnchorLaw
#print axioms ordinaryReduced_eq_rawPair
#print axioms rawAnchorLaw_eq_prod
end Work2.Model
