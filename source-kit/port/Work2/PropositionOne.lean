module

public import Work2.SharpnessMatched
public import Work2.FirstMatching
public import Work2.MimicInvariant
public import Work2.SharpnessPhysical

@[expose] public section

/-! Existence in Proposition 1, witnessed by the explicitly constructed
suspension of the C, B, P, and J_d mixture. The last entry is the intensity
of ordered pairs of distinct occurrence labels at the same position. -/
open MeasureTheory
namespace Work2.Suspension
open Model

abbrev MimicSample := ℝ × (ℤ → ℕ)

/-- All the properties in the frozen existence statement, plus all local
moments and the positive-probability witness to failure of simplicity. -/
def PropositionOneWitness (P : Measure MimicSample) (X : MimicSample → Config) : Prop :=
  IsProbabilityMeasure P ∧ Measurable X ∧ Stationary P X ∧ UnitIntensity P X ∧
  (∀ k : ℕ, LocalMoment P X k) ∧ (∀ᵐ a ∂P, (X a).LatticeSupported) ∧
  (∀ᵐ a ∂P, ∀ x, (X a).mult x ≤ 2) ∧ Matches P X 1 ∧ Matches P X 2 ∧ Matches P X 3 ∧
  collision (occupationLaw P X) = 1/16 ∧ ¬ (∀ᵐ a ∂P, (X a).Simple)

theorem constructed_mimic : PropositionOneWitness (suspendedSource Sharpness.latticeLaw)
    (fun a => config a.1 a.2) :=
  ⟨inferInstance,measurable_config,sharpness_real_stationary,sharpness_unit_intensity,
   sharpness_local_moments,ae_of_all _ (fun _ => lattice_supported _ _),
   sharpness_site_cap,matches_one_of_unit_intensity measurable_config sharpness_unit_intensity,sharpness_matches_two,Sharpness.matches_three,sharpness_collision,
   sharpness_not_almost_sure_simple⟩

theorem proposition_one : ∃ (P : Measure MimicSample) (X : MimicSample → Config),
    PropositionOneWitness P X := ⟨_,_,constructed_mimic⟩

#print axioms constructed_mimic
#print axioms proposition_one
end Work2.Suspension
