module

public import Work2.W9FullCorollary
public import Work2.W10MomentFromTests
public import Work2.W9FirstPeriod
public import Work2.W10Contrapositive

@[expose] public section

/-! Terminal arithmetic implications with the external counting and strict
correlation theorems stated directly on the analytic multiplicities. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace Work2.Arithmetic
open W10 Quantitative

theorem signed_through_four_of_higher (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (hσ : SignedStrictTwoThroughFour h) : SignedStrictThroughFour h := by
  intro n hn h4 F hs
  by_cases h1 : n=1
  · subst n
    exact signed_first_limit h hg F
  · exact hσ (by omega) h4 F hs

theorem corollary_one_count_and_signed (hc : PrintedZeroCount)
    (hσ : SignedStrictTwoThroughFour (normalizedCounting_of_printed hc))
    (d ε : ℝ) (hd : 0<d) (hd' : d<1/2) (he : 0<ε) :
    let h := normalizedCounting_of_printed hc
    let M := corollaryM ε
    let δ := radius M d
    ∃ V₀ : ℝ, ∀ V≥V₀, ε≤fullShortDensity h d V →
      (M⁻¹)^2≤fullDefectDensity h M δ V ∧ (M⁻¹)^2≤fullDefectDensity h (2*M) (δ/2) V :=
  real_corollary_from_signed _ (signedCellGrowth_of_printed hc)
    (signed_through_four_of_higher _ (signedCellGrowth_of_printed hc) hσ) d ε hd hd' he

theorem theorem_three_count_and_signed (hc : PrintedZeroCount)
    (hσ : SignedStrictTwoThroughFour (normalizedCounting_of_printed hc))
    (hg : GapCondition (ordinates (normalizedCounting_of_printed hc))) :
    let h := normalizedCounting_of_printed hc
    (∀ d : ℝ, 0<d → d<1/2 → Tendsto (fullShortDensity h d) atTop (𝓝 0)) ∧
    (∀ M δ : ℝ, 1≤M → 0<δ → δ≤1/2 → Tendsto (fun T =>
      (ordinates h).pZero (fun i => (occurrenceOrder h i).height) T M δ) atTop (𝓝 1)) ∧
    Tendsto (fun T => (fullSimple h T:ℝ)/fullCount h T) atTop (𝓝 1) ∧
    (∀ ell : ℝ, 0<ell → ell<1/2 → Tendsto (fun T => (fullPairs h T ell:ℝ)/fullCount h T) atTop (𝓝 0)) := by
  let h := normalizedCounting_of_printed hc
  have hs := arithmetic_stability_from_signed h (signedCellGrowth_of_printed hc)
    (signed_through_four_of_higher _ (signedCellGrowth_of_printed hc) hσ)
  have hm := momentThree_of_signed_test h (hσ (n:=3) (by decide) (by decide) _ (strict_moment_tensor 2))
  obtain ⟨hshort,_,_,hbin⟩ := zeta_gap_transfer h hm hs hg
  refine ⟨?_,hbin,full_height_ESH h hm hs hg⟩
  intro d hd hd'
  have H := (hshort d hd hd').add (low_partner_vanish h d (Icc (-d) d) (fun u hu=>abs_le.mpr hu))
  simp only [add_zero] at H
  exact H.congr (fun V => by unfold fullShortDensity Ordinates.shortDensity;rw [add_div])

theorem positive_zero_coverage (rh : RiemannHypothesis) (hc : PrintedZeroCount) {s : ℂ}
    (hs : riemannZeta s=0) (hp : 0<s.im) :
    (∃ a : LowLabel,a.1.val=s.im) ∨ (∃ i : ℕ,(occurrenceOrder (normalizedCounting_of_printed hc) i).height=s.im) :=
  positive_zero_height_classes _ rh hs hp

theorem nonsimple_upper_implies_gap_upper (hc : PrintedZeroCount)
    (hσ : SignedStrictTwoThroughFour (normalizedCounting_of_printed hc))
    (hn : 0 < Filter.limsup (fun T => 1-(fullSimple (normalizedCounting_of_printed hc) T:ℝ)/
      fullCount (normalizedCounting_of_printed hc) T) atTop) :
    ∃ τ : ℝ, 0<τ ∧ 0<Filter.limsup ((ordinates (normalizedCounting_of_printed hc)).gapDensity τ) atTop :=
  exceptional_gap_of_nonsimple_limsup _
    (momentThree_of_signed_test _ (hσ (n:=3) (by decide) (by decide) _ (strict_moment_tensor 2)))
    (arithmetic_stability_from_signed _ (signedCellGrowth_of_printed hc)
      (signed_through_four_of_higher _ (signedCellGrowth_of_printed hc) hσ)) hn

#print axioms signed_through_four_of_higher
#print axioms corollary_one_count_and_signed
#print axioms theorem_three_count_and_signed
#print axioms positive_zero_coverage
#print axioms nonsimple_upper_implies_gap_upper
end Work2.Arithmetic
