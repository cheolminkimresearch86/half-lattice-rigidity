module

public import Work2.W8AllCertificates
public import Work2.W8WeightedMoments

@[expose] public section

/-! Canonical configuration-law reduction. The same 17 tests and common tolerance
work simultaneously on all underlying probability spaces. -/
noncomputable section
open MeasureTheory Set Classical
open scoped ENNReal
namespace Work2.W8
open Model Quantitative
universe u

theorem finite_seven_bounds_universal {t : ℝ} (ht : 0<t) (hu : t≤1/16) :
    ∃ T : List StrictProbe, T.length=17 ∧ ∃ ε : ℝ, 0<ε ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω→Config),
      Measurable X → Stationary P X → LocalMoment P X 4 →
      (∀ q ∈ T, factorialTestDiscrepancy P X q.test ≤ ε) → SevenBounds P X t ht := by
  obtain ⟨T,hcard,ε,hε,hT⟩ := finite_seven_bounds (Ω:=Config) ht hu
  refine ⟨T,hcard,ε,hε,?_⟩
  intro Ω _ P _ X hX hst hm htest
  let Q := P.map X
  let Y : Config → Config := id
  letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hY : Measurable Y := measurable_id
  have hsy : Stationary Q Y := by
    intro s
    change (P.map X).map (fun C => C.translate s) = (P.map X).map id
    rw [Measure.map_map (Config.measurable_translate _) hX,Measure.map_id]
    exact hst s
  have hmy : LocalMoment Q Y 4 := by
    intro a b
    exact (integrable_map_measure ((Config.measurable_realCount measurableSet_Icc).pow_const 4).aestronglyMeasurable
      hX.aemeasurable).2 (hm a b)
  have hc2 := hT Q Y hY hsy hmy (by
    intro q hq
    have hi := integrable_factorial_of_stationary hY hsy q.positiveOrder (hmy.lower hY q.order_le_four) q.test
    simpa only [factorialTestDiscrepancy,Q,integral_map hX.aemeasurable hi.aestronglyMeasurable] using! htest q hq)
  have hμ (n b) : tupleAnchorLaw Q Y n b = tupleAnchorLaw P X n b := by
    ext s hs
    rw [tupleAnchorLaw_apply hY _ _ hs,tupleAnchorLaw_apply hX _ _ hs]
    exact lintegral_map ((Measure.measurable_coe hs).comp ((Config.measurable_sampleAnchor n b).comp hY)) hX
  have hIntensity : processIntensity Q Y = processIntensity P X := lintegral_map ((Config.measurable_count measurableSet_Ico).comp hY) hX
  have hκ : factorialReduced Q Y 2 = factorialReduced P X 2 := congrArg unitSlice (hμ 2 false)
  have hν : reducedPairMeasure Q Y = reducedPairMeasure P X := by
    rw [←ordinaryReduced_eq_rawPair hX,←ordinaryReduced_eq_rawPair hY,hμ]
  rcases hc2 with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  have hL : 0<Lscale t := by unfold Lscale;positivity
  have hc : UnitCellL4 P X := by
    intro x
    have hi := h₂ x
    change eLpNorm (fun C : Config => C.realCount (Ico x (x+1))) 4 (P.map X) ≤ 5 at hi
    rw [eLpNorm_map_measure (Config.measurable_realCount measurableSet_Ico).aestronglyMeasurable hX.aemeasurable] at hi
    exact hi
  have hw := (windowCount_mean hY hsy (hmy.lower hY (by decide)) hL).1.aestronglyMeasurable
  have hp := (weightedPair_moments (Cutoffs.innerPolynomial_continuous ht).measurable (inner_mark_le_one ht (by linarith))
    hY h₂ hL (refMean QuantWindows.v (Cutoffs.innerPolynomial t ht) (Lscale t))).2.aestronglyMeasurable
  have ho := (ordinaryPair_sub_integrable ht hu hL hY hsy (hmy.lower hY (by decide)) h₂).aestronglyMeasurable
  rw [hIntensity] at h₁
  rw [hκ] at h₃
  rw [hν] at h₄
  refine ⟨h₁,hc,h₃,h₄,?_,?_,?_⟩
  · exact (integral_map hX.aemeasurable ((hw.sub aestronglyMeasurable_const).pow 2)).symm.le.trans h₅
  · exact (integral_map hX.aemeasurable hp).symm.le.trans h₆
  · exact (integral_map hX.aemeasurable ho).symm.le.trans h₇

#print axioms finite_seven_bounds_universal
end Work2.W8
