module

public import Work2.W10FromSigned
public import W12ActualSignedCells

@[expose] public section

/-! Replace the printed counting input by the concrete theorem for zeta.
The signed correlations of orders 2 through 4 remain explicit hypotheses. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace Work2.Arithmetic
open W10 Quantitative

theorem actual_corollary_one_count_and_signed (rh : RiemannHypothesis)
    (hσ : SignedStrictTwoThroughFour (CountBridge.actual_normalizedCounting rh))
    (d ε : ℝ) (hd : 0<d) (hd' : d<1/2) (he : 0<ε) :
    let h := CountBridge.actual_normalizedCounting rh
    let M := corollaryM ε
    let δ := radius M d
    ∃ V₀ : ℝ, ∀ V≥V₀, ε≤fullShortDensity h d V →
      (M⁻¹)^2≤fullDefectDensity h M δ V ∧ (M⁻¹)^2≤fullDefectDensity h (2*M) (δ/2) V :=
  real_corollary_from_signed _ (CountBridge.actual_signedCellGrowth rh)
    (signed_through_four_of_higher _ (CountBridge.actual_signedCellGrowth rh) hσ) d ε hd hd' he

theorem actual_theorem_three_count_and_signed (rh : RiemannHypothesis)
    (hσ : SignedStrictTwoThroughFour (CountBridge.actual_normalizedCounting rh))
    (hg : GapCondition (ordinates (CountBridge.actual_normalizedCounting rh))) :
    let h := CountBridge.actual_normalizedCounting rh
    (∀ d : ℝ, 0<d → d<1/2 → Tendsto (fullShortDensity h d) atTop (𝓝 0)) ∧
    (∀ M δ : ℝ, 1≤M → 0<δ → δ≤1/2 → Tendsto (fun T =>
      (ordinates h).pZero (fun i => (occurrenceOrder h i).height) T M δ) atTop (𝓝 1)) ∧
    Tendsto (fun T => (fullSimple h T:ℝ)/fullCount h T) atTop (𝓝 1) ∧
    (∀ ell : ℝ, 0<ell → ell<1/2 → Tendsto (fun T => (fullPairs h T ell:ℝ)/fullCount h T) atTop (𝓝 0)) := by
  let h := CountBridge.actual_normalizedCounting rh
  have hs := arithmetic_stability_from_signed h (CountBridge.actual_signedCellGrowth rh)
    (signed_through_four_of_higher _ (CountBridge.actual_signedCellGrowth rh) hσ)
  have hm := momentThree_of_signed_test h (hσ (n:=3) (by decide) (by decide) _ (strict_moment_tensor 2))
  obtain ⟨hshort,_,_,hbin⟩ := zeta_gap_transfer h hm hs hg
  refine ⟨?_,hbin,full_height_ESH h hm hs hg⟩
  intro d hd hd'
  have H := (hshort d hd hd').add (low_partner_vanish h d (Icc (-d) d) (fun u hu=>abs_le.mpr hu))
  simp only [add_zero] at H
  exact H.congr (fun V => by unfold fullShortDensity Ordinates.shortDensity;rw [add_div])

theorem actual_positive_zero_coverage (rh : RiemannHypothesis) {s : ℂ}
    (hs : riemannZeta s=0) (hp : 0<s.im) :
    (∃ a : LowLabel,a.1.val=s.im) ∨ (∃ i : ℕ,(occurrenceOrder (CountBridge.actual_normalizedCounting rh) i).height=s.im) :=
  positive_zero_height_classes _ rh hs hp

theorem actual_nonsimple_upper_implies_gap_upper (rh : RiemannHypothesis)
    (hσ : SignedStrictTwoThroughFour (CountBridge.actual_normalizedCounting rh))
    (hn : 0 < Filter.limsup (fun T => 1-(fullSimple (CountBridge.actual_normalizedCounting rh) T:ℝ)/
      fullCount (CountBridge.actual_normalizedCounting rh) T) atTop) :
    ∃ τ : ℝ, 0<τ ∧ 0<Filter.limsup ((ordinates (CountBridge.actual_normalizedCounting rh)).gapDensity τ) atTop :=
  exceptional_gap_of_nonsimple_limsup _
    (momentThree_of_signed_test _ (hσ (n:=3) (by decide) (by decide) _ (strict_moment_tensor 2)))
    (arithmetic_stability_from_signed _ (CountBridge.actual_signedCellGrowth rh)
      (signed_through_four_of_higher _ (CountBridge.actual_signedCellGrowth rh) hσ)) hn

#print axioms actual_corollary_one_count_and_signed
#print axioms actual_theorem_three_count_and_signed
#print axioms actual_positive_zero_coverage
#print axioms actual_nonsimple_upper_implies_gap_upper
end Work2.Arithmetic
