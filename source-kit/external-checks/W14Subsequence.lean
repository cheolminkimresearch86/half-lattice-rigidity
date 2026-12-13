module

public import W14Arithmetic
public import Work2.W10AHPairs

@[expose] public section

/-! Two consequences of the arithmetic results for the actual occurrences.
The AH window is at large height. The ordered positive unfolded sequence
uses heights above one, and fullShortDensity also counts low partners. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace Work2.Arithmetic
open W10 Quantitative CountBridge

theorem arithmetic_subsequence (rh : RiemannHypothesis) {ι : Type*} {l : Filter ι}
    (V : ι → ℝ) (hV : Tendsto V l atTop)
    (hD : ∀ M δ : ℝ, 0<M → 0<δ →
      Tendsto (fun i => fullDefectDensity (actual_normalizedCounting rh) M δ (V i)) l (𝓝 0))
    {d : ℝ} (hd : 0<d) (hd' : d<1/2) :
    Tendsto (fun i => fullShortDensity (actual_normalizedCounting rh) d (V i)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let M := corollaryM ε
  have hM : 0<M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨V₀,H⟩ := arithmetic_corollary_one rh d ε hd hd' he
  have hh := (hD M (radius M d) hM (radius_pos hd' hM)).eventually_lt_const
    (show 0<M⁻¹^2 by positivity)
  filter_upwards [hV.eventually (eventually_ge_atTop V₀),hh,
    hV.eventually (eventually_gt_atTop 0)] with i hi hi' hz
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (show 0≤fullShortDensity (actual_normalizedCounting rh) d (V i) by
      unfold fullShortDensity; positivity)]
  exact lt_of_not_ge (fun hee => (not_le_of_gt hi') (H (V i) hi hee).1)

theorem actual_ordinary_AH_gap (rh : RiemannHypothesis)
    (hAH : OrdinaryAHPairs (fun i => (occurrenceOrder (actual_normalizedCounting rh) i).height)) :
    GapCondition (ordinates (actual_normalizedCounting rh)) :=
  ordinary_gap_condition _ _ (fun i => (occurrenceOrder (actual_normalizedCounting rh) i).property.1.le)
    (ordinate_eq_phi _) hAH

theorem actual_strong_AH_gap (rh : RiemannHypothesis)
    (hAH : StrongAHPairs (fun i => (occurrenceOrder (actual_normalizedCounting rh) i).height)) :
    GapCondition (ordinates (actual_normalizedCounting rh)) :=
  actual_ordinary_AH_gap rh (ordinary_of_strong hAH)

theorem actual_ordinary_AH_consequences (rh : RiemannHypothesis)
    (hAH : OrdinaryAHPairs (fun i => (occurrenceOrder (actual_normalizedCounting rh) i).height)) :
    let h := actual_normalizedCounting rh
    (∀ d : ℝ, 0<d → d<1/2 → Tendsto (fullShortDensity h d) atTop (𝓝 0)) ∧
    (∀ M δ : ℝ, 1≤M → 0<δ → δ≤1/2 → Tendsto (fun T =>
      (ordinates h).pZero (fun i => (occurrenceOrder h i).height) T M δ) atTop (𝓝 1)) ∧
    Tendsto (fun T => (fullSimple h T:ℝ)/fullCount h T) atTop (𝓝 1) ∧
    (∀ ell : ℝ, 0<ell → ell<1/2 → Tendsto (fun T => (fullPairs h T ell:ℝ)/fullCount h T) atTop (𝓝 0)) :=
  theorem_three rh (actual_ordinary_AH_gap rh hAH)

#check arithmetic_subsequence
#check actual_ordinary_AH_gap
#check actual_strong_AH_gap
#check actual_ordinary_AH_consequences
#print axioms arithmetic_subsequence
#print axioms actual_ordinary_AH_gap
#print axioms actual_strong_AH_gap
#print axioms actual_ordinary_AH_consequences

end Work2.Arithmetic
