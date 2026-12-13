module

public import Work2.W13PhysicalUnsmooth
public import Work2.W13ActualOrdinary

@[expose] public section

/-! The unweighted dyadic average of a finite product of linear statistics
of the actual zeta occurrences under RH. The target is a frequency moment,
before comparison with the sine determinant and factorial inversion. -/
noncomputable section
open Filter MeasureTheory Set
open scoped FourierTransform Topology ContDiff
namespace Work2.Arithmetic
open CountBridge

theorem actual_physical_ordinary_frequency (rh : RiemannHypothesis)
    {A : Type*} [Fintype A] [DecidableEq A] (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ)
    (hb : ∀ i, 0 ≤ b i) (ht : (∑ i,b i) < 2)
    (hs : ∀ i,tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Icc (-b i) (b i)) :
    Tendsto (fun T : ℝ => (T:ℂ)⁻¹ * (∫ x in Ioc T (2*T),
      ∏ i, physicalZeroStatistic (actual_normalizedCounting rh) (g i) x T))
      atTop (𝓝 (sineOrdinaryFrequencyMoment (fun i => ∫ y, g i y)
        (fun i => 𝓕 (g i : ℝ → ℂ)))) :=
  DyadicCutoff.remove_dyadic_weight
    (fun T x => ∏ i, physicalZeroStatistic (actual_normalizedCounting rh) (g i) x T) _
    (fun _ ht => integrable_physical_product _ g ht)
    (dyadic_product_square _ g (actual_uniformPhysicalMoment_all rh _))
    (fun _ hw hc hsupp => actual_smoothed_physical_ordinary_frequency rh b g hb ht hs hw hc hsupp)

#check actual_physical_ordinary_frequency
#print axioms actual_physical_ordinary_frequency

end Work2.Arithmetic
