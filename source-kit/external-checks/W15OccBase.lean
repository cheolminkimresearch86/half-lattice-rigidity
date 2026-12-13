module

public import Work2.W13OccurrenceLimit
public import Work2.W13SineOrdinary
public import Work2.W14BumpRate

@[expose] public section

/-! A uniform ordinary moment estimate on a class stable under identifying
occurrences. The loss uses the number of all binary relations on four labels
as a bound for the number of partitions in each of four inversion steps. -/
open MeasureTheory Finset
open scoped FourierTransform
namespace Work2.Arithmetic

def occLoss : ℕ := (1+2^16)^4

def OrdinaryTolerance (h : normalizedCounting) (Δ K τ T : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A], Fintype.card A ≤ 4 →
    ∀ (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ),
    (∀ i, 0 ≤ b i) → (∑ i,b i) ≤ Δ →
    (∀ i,tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i)) →
    (∀ i x, ‖g i x‖ ≤ 1) → (∀ i x, ‖g i x‖ ≤ K/(1+|x|)^4) →
    ‖(T:ℂ)⁻¹ * (∫ x in Set.Ioc T (2*T), ∏ i,physicalZeroStatistic h (g i) x T) -
      sineOrdinaryFrequencyMoment (fun i => ∫ y,g i y) (fun i => 𝓕 (g i : ℝ → ℂ))‖ ≤ τ

#print axioms occLoss
#print axioms OrdinaryTolerance
end Work2.Arithmetic
