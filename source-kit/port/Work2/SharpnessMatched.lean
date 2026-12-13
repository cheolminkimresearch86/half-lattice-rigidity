module

public import Work2.SharpnessGrid
public import Work2.TripleMarginal

@[expose] public section

/-! Order-three matching for the explicitly constructed suspended mixture. -/
namespace Work2.Sharpness
open MeasureTheory Work2.Model Work2.Suspension

theorem matches_three : Matches (suspendedSource latticeLaw) (fun x => config x.1 x.2) 3 := by
  intro F hF
  exact (suspended_triple_reference F hF).trans
    ((grid_sine_reanchor F).trans (physical_triple_reference F hF).symm)

#print axioms matches_three
end Work2.Sharpness
