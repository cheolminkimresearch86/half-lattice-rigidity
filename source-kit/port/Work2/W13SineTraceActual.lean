module

public import Work2.W13SineTraceDeterminant
public import Work2.W13ActualUnsmooth

@[expose] public section

/-! Dyadic ordinary moments of the actual linear statistics, with the
right hand side expressed directly as the sum of determinantal sine
integrals over all equality partitions of the arguments. -/
noncomputable section
open Filter MeasureTheory Set
open scoped FourierTransform Topology
namespace Work2.Arithmetic
open CountBridge

theorem actual_physical_ordinary_sine_determinant (rh : RiemannHypothesis)
    {A : Type*} [Fintype A] [DecidableEq A] (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ)
    (hb : ∀ i, 0 ≤ b i) (ht : (∑ i,b i) < 2)
    (hs : ∀ i,tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Icc (-b i) (b i)) :
    Tendsto (fun T : ℝ => (T:ℂ)⁻¹ * (∫ x in Ioc T (2*T),
      ∏ i, physicalZeroStatistic (actual_normalizedCounting rh) (g i) x T))
      atTop (𝓝 (sineOrdinaryDeterminant g)) := by
  rw [sine_ordinary_determinant_moment b g hb ht hs]
  exact actual_physical_ordinary_frequency rh b g hb ht hs

#check actual_physical_ordinary_sine_determinant
#print axioms actual_physical_ordinary_sine_determinant
end Work2.Arithmetic
