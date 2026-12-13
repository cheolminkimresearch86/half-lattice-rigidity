module

public import Work2.W8TheoremTwo
public import Work2.W8UniversalCertificates

@[expose] public section

/-! The final statement through the single jointly certified finite list.
The same robust and small-scale proof is shared by both entry points. -/
noncomputable section
open MeasureTheory
namespace Work2.W8
open Model Quantitative
theorem theorem_two_printed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → Config) : TheoremTwoTarget P X := by
  intro hX hs hu hm h₂ h₃ h₄ d M hd hd' hM hD
  apply close_theorem_two hX hs hm h₂ hd hd' hM hD
  intro ht hsize
  obtain ⟨T,_,ε,hε,hT⟩ := finite_seven_bounds_universal ht hsize
  apply hT P X hX hs hm
  intro q _
  have matchN {n : ℕ} (h₀ : 0<n) (h₁ : n≤4) : Matches P X n := by
    interval_cases n
    · exact matches_one_of_unit_intensity hX hu
    · exact h₂
    · exact h₃
    · exact h₄
  simp only [factorialTestDiscrepancy, matchN q.positiveOrder q.order_le_four q.test q.strict,
    sub_self, norm_zero]
  exact hε.le
#print axioms theorem_two_printed
end Work2.W8
