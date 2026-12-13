module

public import Work2.W8ExplicitVariance
public import Work2.W8ProductBand

@[expose] public section

/-! A finite collection of eight actual strict Schwartz tests suffices for the
sixth Appendix A condition. The tests are fixed before the process is chosen. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Work2.W8
open Model Quantitative

structure VarianceTests where
  meanTest : SchwartzMap (Coordinates 2) ℂ
  squareTest (d : PairDiagram) : SchwartzMap (Coordinates d.arity) ℂ
  meanStrict : StrictTest meanTest
  squareStrict (d : PairDiagram) : StrictTest (squareTest d)

def VarianceTests.agrees {Ω : Type*} [MeasurableSpace Ω] (T : VarianceTests) (P : Measure Ω) (X : Ω → Config)
    (t : ℝ) (ht : 0<t) : Prop :=
  factorialTestDiscrepancy P X T.meanTest ≤ pairCutoffBudget t (Lscale t) (Cutoffs.innerPolynomial t ht)/3 ∧
  ∀ d, factorialTestDiscrepancy P X (T.squareTest d) ≤ diagramCutoffBudget t (Lscale t)/3

theorem finite_weighted_variance {Ω : Type*} [MeasurableSpace Ω] {t : ℝ} (ht : 0<t) (hu : t≤1/16) :
    ∃ T : VarianceTests, ∀ (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Config),
      Measurable X → UnitCellL4 P X → T.agrees P X t ht →
      (∫ ω, (weightedPair (X ω) (Lscale t) (Cutoffs.innerPolynomial t ht)
        - refMean QuantWindows.v (Cutoffs.innerPolynomial t ht) (Lscale t))^2 ∂P) ≤ 8*t+t/4 := by
  let a := varianceTaper t (Lscale t)
  have hap : 0<a := varianceTaper_pos ht (by unfold Lscale;positivity)
  have ha' : a≤t/2 := varianceTaper_band _ _
  obtain ⟨F,hF,eqF⟩ := Band.strict_pair_kernel ht hu hap ha'
  choose S hS eqS using fun d : PairDiagram => Band.strict_diagram d ht hu hap ha'
  let T : VarianceTests := ⟨F,S,hF,hS⟩
  refine ⟨T,?_⟩
  intro P _ X hX hc H
  have hL : 0<Lscale t := by unfold Lscale;positivity
  obtain ⟨hi,hi'⟩ := weighted_L1 (Cutoffs.innerPolynomial_continuous ht).measurable
    (inner_mark_le_one ht (by linarith)) hX hc hL
  apply variance_width_certificate ht hu P X hX hc
  constructor
  · rw [taperedDiscrepancy_eq_test (g:=pairKernel (Cutoffs.innerPolynomial t ht) (Lscale t)) (a:=a) hX hi F (fun x => by simpa only [coordinateTaper,Complex.ofReal_mul,Complex.ofReal_prod] using! eqF x)]
    exact H.1
  · intro d
    rw [taperedDiscrepancy_eq_test (a:=a) hX (hi' d) (S d) (fun x => by simpa only [coordinateTaper,Complex.ofReal_mul,Complex.ofReal_prod] using! eqS d x)]
    exact H.2 d

theorem varianceTests_of_matches {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}
    {t : ℝ} (ht : 0<t) (T : VarianceTests) (h₂ : Matches P X 2) (h₃ : Matches P X 3) (h₄ : Matches P X 4) :
    T.agrees P X t ht := by
  have hL : 0<Lscale t := by unfold Lscale;positivity
  constructor
  · unfold factorialTestDiscrepancy
    rw [h₂ _ T.meanStrict,sub_self,norm_zero]
    unfold pairCutoffBudget
    positivity
  · intro d
    have hm : Matches P X d.arity := by cases d <;> first | exact h₂ | exact h₃ | exact h₄
    unfold factorialTestDiscrepancy
    rw [hm _ (T.squareStrict d),sub_self,norm_zero]
    unfold diagramCutoffBudget
    positivity

theorem weighted_variance_of_matches {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Config} {t : ℝ} (ht : 0<t) (hu : t≤1/16) (hX : Measurable X) (hc : UnitCellL4 P X)
    (h₂ : Matches P X 2) (h₃ : Matches P X 3) (h₄ : Matches P X 4) :
    (∫ ω, (weightedPair (X ω) (Lscale t) (Cutoffs.innerPolynomial t ht)
      - refMean QuantWindows.v (Cutoffs.innerPolynomial t ht) (Lscale t))^2 ∂P) ≤ 8*t+t/4 := by
  obtain ⟨T,hT⟩ := finite_weighted_variance (Ω:=Ω) ht hu
  exact hT P X hX hc (varianceTests_of_matches ht T h₂ h₃ h₄)

#print axioms finite_weighted_variance
#print axioms weighted_variance_of_matches
end Work2.W8
