module
public import Work2.W13PhysicalIntegrable
public import Work2.W13PhysicalOrdinary
public import Work2.W13DyadicCutoff

@[expose] public section

/-! Removing the height cutoff for arbitrary finite nonempty products.
Only the envelope, not the prime moment expansion, is used at double order. -/
noncomputable section
open Finset Filter MeasureTheory Set
open scoped FourierTransform Topology ContDiff
namespace Work2.Arithmetic

theorem physical_ordinary_frequency {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (h : normalizedCounting) (he : TranslatedExplicitFormula h)
    (hm : ∀ n, 0<n → UniformPhysicalMoment h n)
    (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ)
    (hb : ∀ i, 0 ≤ b i) (ht : (∑ i,b i) < 2)
    (hs : ∀ i,tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Icc (-b i) (b i)) :
    Tendsto (fun T : ℝ => (T:ℂ)⁻¹ * (∫ x in Ioc T (2*T),
      ∏ i, physicalZeroStatistic h (g i) x T))
      atTop (𝓝 (sineOrdinaryFrequencyMoment (fun i => ∫ y, g i y)
        (fun i => 𝓕 (g i : ℝ → ℂ)))) :=
  DyadicCutoff.remove_dyadic_weight (fun T x => ∏ i, physicalZeroStatistic h (g i) x T) _
    (fun _ ht => integrable_physical_product h g ht)
    (dyadic_product_square h g (hm _ (mul_pos (by decide) Fintype.card_pos)))
    (fun _ hw hc hsupp => smoothed_physical_ordinary_frequency h he (hm _ Fintype.card_pos)
      b g hb ht hs hw hc hsupp)

#check physical_ordinary_frequency
#print axioms physical_ordinary_frequency

end Work2.Arithmetic
