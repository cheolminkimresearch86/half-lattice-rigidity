module

public import Work2.W13OccurrenceFinal
public import Work2.W13PhysicalExtension
public import Work2.W13PhysicalUniform
public import W14ActualCountTransfer

@[expose] public section

/-! End-to-end arithmetic conclusions for the actual zero occurrences.
The parameter is the standard Mathlib RH proposition. Quantitative
computability of a uniform threshold is treated in separate modules. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace Work2.Arithmetic
open W10 Quantitative Model CountBridge

theorem lemma_three (rh : RiemannHypothesis) :
    SignedAllOrders (actual_normalizedCounting rh) ∧
    ∀ F : SchwartzMap (Coordinates 1) ℂ,
      Tendsto (signedTest (actual_normalizedCounting rh) F) atTop (𝓝 (sineTest F)) := by
  refine ⟨?_,signed_first_limit _ (actual_signedCellGrowth rh)⟩
  apply signed_of_physical_tensors _ (actual_signedCellGrowth rh)
    (fun n hn => actual_uniformPhysicalMoment rh (by omega))
  intro k hk G hG
  exact physical_tensor_limit _ (Weil.Native.actualTranslatedExplicitFormula rh)
    (fun _ hn => actual_uniformPhysicalMoment rh hn) (by omega) G hG

theorem lemma_three_all (rh : RiemannHypothesis) {n : ℕ} (hn : 2≤n)
    (F : SchwartzMap (Coordinates n) ℂ) (hs : StrictTest F) :
    Tendsto (signedTest (actual_normalizedCounting rh) F) atTop (𝓝 (sineTest F)) :=
  (lemma_three rh).1 hn F hs

theorem actual_signed_two_to_four (rh : RiemannHypothesis) :
    SignedStrictTwoThroughFour (actual_normalizedCounting rh) :=
  signed_through_four_of_all (lemma_three rh).1

theorem arithmetic_corollary_one (rh : RiemannHypothesis)
    (d ε : ℝ) (hd : 0<d) (hd' : d<1/2) (he : 0<ε) :
    let h := actual_normalizedCounting rh
    let M := corollaryM ε
    let δ := radius M d
    ∃ V₀ : ℝ, ∀ V≥V₀, ε≤fullShortDensity h d V →
      (M⁻¹)^2≤fullDefectDensity h M δ V ∧ (M⁻¹)^2≤fullDefectDensity h (2*M) (δ/2) V :=
  actual_corollary_one_count_and_signed rh (actual_signed_two_to_four rh) d ε hd hd' he

theorem theorem_three (rh : RiemannHypothesis)
    (hg : GapCondition (ordinates (actual_normalizedCounting rh))) :
    let h := actual_normalizedCounting rh
    (∀ d : ℝ, 0<d → d<1/2 → Tendsto (fullShortDensity h d) atTop (𝓝 0)) ∧
    (∀ M δ : ℝ, 1≤M → 0<δ → δ≤1/2 → Tendsto (fun T =>
      (ordinates h).pZero (fun i => (occurrenceOrder h i).height) T M δ) atTop (𝓝 1)) ∧
    Tendsto (fun T => (fullSimple h T:ℝ)/fullCount h T) atTop (𝓝 1) ∧
    (∀ ell : ℝ, 0<ell → ell<1/2 → Tendsto (fun T => (fullPairs h T ell:ℝ)/fullCount h T) atTop (𝓝 0)) :=
  actual_theorem_three_count_and_signed rh (actual_signed_two_to_four rh) hg

theorem exceptional_gap (rh : RiemannHypothesis)
    (hn : 0 < Filter.limsup (fun T => 1-(fullSimple (actual_normalizedCounting rh) T:ℝ)/
      fullCount (actual_normalizedCounting rh) T) atTop) :
    ∃ τ : ℝ, 0<τ ∧ 0<Filter.limsup ((ordinates (actual_normalizedCounting rh)).gapDensity τ) atTop :=
  actual_nonsimple_upper_implies_gap_upper rh (actual_signed_two_to_four rh) hn

#check lemma_three
#check lemma_three_all
#check arithmetic_corollary_one
#check theorem_three
#check exceptional_gap
#print axioms lemma_three
#print axioms lemma_three_all
#print axioms arithmetic_corollary_one
#print axioms theorem_three
#print axioms exceptional_gap
end Work2.Arithmetic
