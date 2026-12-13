module

public import Work2.W8ExactMatching
public import Work2.W8ExactMixture
public import Work2.W8AnchorDiagonal
public import Work2.W8CutoffFourier
public import Work2.W8PositiveCells

@[expose] public section

/-! Smooth edge-minus-inner frequency tests, the ordinary diagonal, and strict matching. -/
noncomputable section
open Filter MeasureTheory Set ProbabilityTheory SchwartzMap
open scoped FourierTransform ContDiff
namespace Work2.W8
open Model Cutoffs
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem integrable_schwartz_factorial (hX : Measurable X) (hs : Stationary P X)
    (hm : LocalMoment P X 2) (f : SchwartzMap ℝ ℂ) : Integrable f (factorialPairReduced P X) := by
  have hi := integrable_schwartz_reducedPair hX hs hm f
  rw [reducedPairMeasure_diagonal hX] at hi
  exact hi.left_of_add_measure

theorem pairing_eq_factorial (hX : Measurable X) (hs : Stationary P X)
    (hu : UnitIntensity P X) (hm : LocalMoment P X 2)
    (f : SchwartzMap ℝ ℂ) (b : ℝ → ℝ) (he : inverseWeight b = f) :
    pairing (reducedPairMeasure P X) b = ((∫ u, f u ∂factorialPairReduced P X) + f 0).re := by
  have hi := integrable_schwartz_factorial hX hs hm f
  rw [pairing,he,reducedPairMeasure_diagonal hX,processIntensity_eq_one hX hu,one_smul,
    integral_add_measure hi (integrable_dirac (by finiteness)), integral_dirac]

theorem raw_match_strict [IsProbabilityMeasure P] (hX : Measurable X) (hs : Stationary P X)
    (hu : UnitIntensity P X) (hm : LocalMoment P X 2) (h₂ : Matches P X 2)
    (f : SchwartzMap ℝ ℂ) (b : ℝ → ℝ) (he : inverseWeight b = f)
    {a : ℝ} (ha : a < 1) (hf : tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Icc (-a) a) :
    pairing (reducedPairMeasure P X) b = sinePairing b := by
  rw [pairing_eq_factorial hX hs hu hm f b he,
    factorial_match_strict hX hs hm h₂ f ha hf (integrable_schwartz_factorial hX hs hm f),
    sinePairing,he,add_comm]

variable {γ : ℝ} (K : Cutoffs.Kernel γ) (hk : ContDiff ℝ ∞ K.density)

def differenceTest : SchwartzMap ℝ ℂ := physicalTest K hk (1/2) - physicalTest K hk (1/2-2*γ)

theorem inverse_to_physical (r : ℝ) : inverseWeight (window K r) = physicalTest K hk r := by
  ext x
  rw [physicalTest_apply, inverseWeight, inverse]
  simp only [mul_comm]

theorem inverse_to_difference : inverseWeight (difference K) = differenceTest K hk := by
  ext x
  change inverseWeight (fun ξ => edge K ξ - inner K ξ) x = _
  unfold edge Cutoffs.inner
  rw [inverseWeight_sub (window_integrable K (1/2-2*γ)) (window_integrable K (1/2))]
  simp only [inverse_to_physical K hk, differenceTest,SchwartzMap.sub_apply]

theorem differenceTest_band (hγ : 0 ≤ γ) :
    tsupport (𝓕 ((differenceTest K hk) : ℝ → ℂ)) ⊆ Icc (-(1/2+γ)) (1/2+γ) := by
  let e := physicalTest K hk (1/2)
  let i := physicalTest K hk (1/2-2*γ)
  change tsupport (fourierTransformCLM ℝ (e-i)) ⊆ _
  rw [map_sub]
  apply (closure_minimal (t := tsupport (𝓕 (e : ℝ → ℂ)) ∪ tsupport (𝓕 (i : ℝ → ℂ))) _ ((isClosed_tsupport _).union (isClosed_tsupport _))).trans
  · apply union_subset
    · apply (physicalTest_band K hk _).trans; apply Icc_subset_Icc <;> linarith
    · apply (physicalTest_band K hk _).trans; apply Icc_subset_Icc <;> linarith
  · intro x hx
    by_contra hh
    have he : (𝓕 e) x = 0 := by
      by_contra hn; exact hh (Or.inl (subset_closure hn))
    have hi : (𝓕 i) x = 0 := by
      by_contra hn; exact hh (Or.inr (subset_closure hn))
    apply hx
    simp [he,hi]

theorem difference_zero_value (hγ : γ < 1/8) : differenceTest K hk 0 = ((4*γ:ℝ):ℂ) := by
  rw [← show inverseWeight (difference K) 0 = differenceTest K hk 0 from congrFun (inverse_to_difference K hk) 0]
  have he : inverseWeight (difference K) 0 = inverse (difference K) 0 := by simp [inverseWeight,inverse,mul_comm]
  rw [he,Cutoffs.inverse_zero,integral_complex_ofReal,difference_integral K hγ]

#print axioms raw_match_strict
#print axioms inverse_to_difference
#print axioms differenceTest_band
end Work2.W8
