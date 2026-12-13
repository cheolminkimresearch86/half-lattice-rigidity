module

public import Work2.ActiveVariance
public import Work2.OrderThree

@[expose] public section

/-! Theorem 1 of the frozen manuscript. The hypotheses and both conclusions
are recorded in the definition TheoremOneTarget in Model.lean. -/
open MeasureTheory
namespace Work2.Model
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Config)

/-- Half-lattice simplicity and the full reduced raw pair measure, with the
same-occurrence atom. No ergodicity or arithmetic assumption is required. -/
theorem half_lattice_simplicity : TheoremOneTarget P X := by
  intro hX hs hu h₄ hl hm₂ hm₃ hm₄
  exact conclusions_of_conditional_variance hX hs hu h₄ hl hm₂ hm₃
    (active_variance_from_matches hX hs hu h₄ hl hm₂ hm₃ hm₄)

#print axioms half_lattice_simplicity
#print axioms ergodic_half_lattice_simplicity
end Work2.Model
