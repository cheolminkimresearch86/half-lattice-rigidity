module
public import Work2.W13OccurrenceLimit
public import Work2.W13PhysicalUnsmooth
public import Work2.W13SineOrdinary
@[expose] public section

/-! Identify the ordinary frequency limit with the sum of physical sine
diagrams, then invert the partition expansion on both sides. -/
noncomputable section
open Filter MeasureTheory
open scoped FourierTransform Topology
namespace Work2.Arithmetic

theorem physical_ordinary_diagram_limit (h : normalizedCounting) (he : TranslatedExplicitFormula h)
    (hm : ∀ n, 0<n → UniformPhysicalMoment h n) : physicalOrdinaryConverges h := by
  intro A _ _ _ b g hb ht hs
  rw [sine_ordinary_moment b g hb ht hs]
  exact physical_ordinary_frequency h he hm b g hb ht hs

theorem physical_tensor_limit (h : normalizedCounting) (he : TranslatedExplicitFormula h)
    (hm : ∀ n, 0<n → UniformPhysicalMoment h n)
    {n : ℕ} (hn : 0<n) (F : SchwartzMap (Model.Coordinates n) ℂ) (hf : TensorProbe F) :
    Tendsto (physicalTest h F) atTop (𝓝 (sineTest F)) :=
  physical_tensor_of_ordinary h (physical_ordinary_diagram_limit h he hm) hn F hf

#check physical_tensor_limit
#print axioms physical_ordinary_diagram_limit
#print axioms physical_tensor_limit
end Work2.Arithmetic
