module

public import Work2.TheoremOne
public import Work2.Formulation

@[expose] public section

/-! The Borel-set formulation of Theorem 1 as an equality of two actual
measures. The anchor interval has length one, so no rescaling is necessary. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Work2.Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem half_lattice_simplicity_and_pair_measure [IsProbabilityMeasure P]
    (hX : Measurable X) (hs : Stationary P X) (hu : UnitIntensity P X)
    (hm : LocalMoment P X 4) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported)
    (h₂ : Matches P X 2) (h₃ : Matches P X 3) (h₄ : Matches P X 4) :
    (∀ᵐ ω ∂P, (X ω).Simple) ∧ reducedPairMeasure P X = pairMeasure := by
  obtain ⟨h,m⟩ := half_lattice_simplicity P X hX hs hu hm hl h₂ h₃ h₄
  exact ⟨h,(pairConclusion_iff_measure_eq hX).mp m⟩

#print axioms half_lattice_simplicity_and_pair_measure
#print axioms pairConclusion_iff_measure_eq
end Work2.Model
