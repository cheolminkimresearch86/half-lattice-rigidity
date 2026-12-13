module

public import Work2.W8Exact
public import Work2.Formulation

@[expose] public section

/-! Literal measure equality obtained from the v0.9.4 printed proof route. -/
open MeasureTheory
namespace Work2.W8
open Model
theorem printed_pair_measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Config} (hX : Measurable X) (hs : Stationary P X) (hu : UnitIntensity P X)
    (hm : LocalMoment P X 4) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported)
    (h₂ : Matches P X 2) (h₃ : Matches P X 3) (h₄ : Matches P X 4) :
    (∀ᵐ ω ∂P, (X ω).Simple) ∧ reducedPairMeasure P X = pairMeasure := by
  obtain ⟨h,m⟩ := half_lattice_simplicity_printed (P:=P) (X:=X) hX hs hu hm hl h₂ h₃ h₄
  exact ⟨h,(pairConclusion_iff_measure_eq hX).mp m⟩
#print axioms printed_pair_measure
end Work2.W8
