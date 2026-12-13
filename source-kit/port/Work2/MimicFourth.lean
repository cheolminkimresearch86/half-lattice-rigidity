module

public import Work2.MimicInvariant
public import Work2.SharpnessMatched
public import Work2.SharpnessPhysical

@[expose] public section

/-! Failure of fourth-order matching for the explicit nonsimple mimic. -/
open MeasureTheory
namespace Work2.Suspension
open Model

theorem sharpness_nonsimple_probability :
    suspendedSource Sharpness.latticeLaw {a | ¬ (config a.1 a.2).Simple} = 1/16 := by
  rw [← suspended_has_double_probability]
  apply measure_congr
  filter_upwards [sharpness_site_cap] with a ha
  constructor
  · intro h
    change ¬ (∀ x, (config a.1 a.2).mult x ≤ 1) at h
    push_neg at h
    obtain ⟨x,hx⟩ := h
    exact ⟨x,by have := ha x; omega⟩
  · rintro ⟨x,hx⟩ hs
    have := hs x
    omega

theorem sharpness_not_matches_four :
    ¬ Matches (suspendedSource Sharpness.latticeLaw) (fun a => config a.1 a.2) 4 :=
  fourth_matching_excluded_of_third Sharpness.matches_three

#print axioms sharpness_nonsimple_probability
#print axioms sharpness_not_matches_four
end Work2.Suspension
