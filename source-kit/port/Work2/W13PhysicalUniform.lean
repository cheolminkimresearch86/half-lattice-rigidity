module

public import Work2.W12WeilFrozen
public import Work2.W13PhysicalBroad
public import Work2.W9PhysicalTransfer
public import W12ActualSignedCells

@[expose] public section

/-! Uniform physical moments for all positive integer orders, conditional
only on RH. The proof uses the actual local counting theorem, including
both signed heights and analytic multiplicities. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Work2.Arithmetic
open CountBridge

theorem actual_physical_broad_even (rh : RiemannHypothesis) {n : ℕ} (hn : 0<n) :
    ∃ D : ℝ, 0≤D ∧ ∀ᶠ T : ℝ in atTop, (∫⁻ s in Ioc (T/4) (4*T),
      (centeredPhysicalMajorant (actual_normalizedCounting rh) (2*n) (Real.log T/(2*Real.pi)) s)^(2*n)) ≤
        ENNReal.ofReal T * ENNReal.ofReal D :=
  centeredPhysicalMajorant_broad_even _ (Weil.Native.actualTranslatedExplicitFormula rh) hn

theorem actual_physical_cell_moments (rh : RiemannHypothesis) {n : ℕ} (hn : 0<n) :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ T : ℝ in atTop, ∀ j : ℤ,
      (∫⁻ s in Ioc T (2*T),((scaledPhysicalCell (actual_normalizedCounting rh)
        (Real.log T/(2*Real.pi)) s j).card:ℝ≥0∞)^n) ≤
      ENNReal.ofReal T*(ENNReal.ofReal (K*(1+|(j:ℝ)|)))^n := by
  obtain ⟨E,hE,hfar⟩ := physical_far_of_source rh actual_sourceCount
  obtain ⟨D,hD,hM⟩ := actual_physical_broad_even rh hn
  refine ⟨max (4+D) (2*E),by positivity,?_⟩
  filter_upwards [hM,eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (2*Real.pi)]
    with T hMoment hT hlog
  exact cellMoment_of_wide_even_far _ hE hfar hn
    ((le_div_iff₀ (by positivity)).2 (by simpa using hlog)) hT hD hMoment

theorem actual_uniformPhysicalMoment (rh : RiemannHypothesis) {n : ℕ} (hn : 0<n) :
    UniformPhysicalMoment (actual_normalizedCounting rh) n := by
  obtain ⟨K,hK,hM⟩ := actual_physical_cell_moments rh hn
  exact uniformPhysicalMoment_of_cell_bounds _ hn hK hM

/-- The only remaining analytic premise is convergence of the physical
factorial statistic for the specified test. -/
theorem actual_signed_limit_of_physical (rh : RiemannHypothesis) {n : ℕ} (hn : 0<n)
    (F : SchwartzMap (Model.Coordinates n) ℂ) {z : ℂ}
    (ht : Tendsto (physicalTest (actual_normalizedCounting rh) F) atTop (𝓝 z)) :
    Tendsto (signedTest (actual_normalizedCounting rh) F) atTop (𝓝 z) :=
  signed_limit_of_physical _ (actual_signedCellGrowth rh) F (actual_uniformPhysicalMoment rh hn) ht

theorem actual_periodic_limit_of_physical (rh : RiemannHypothesis) {n : ℕ} (hn : 0<n)
    (F : SchwartzMap (Model.Coordinates n) ℂ) {z : ℂ}
    (ht : Tendsto (physicalTest (actual_normalizedCounting rh) F) atTop (𝓝 z)) :
    Tendsto (perTest F) atTop (𝓝 z) :=
  periodic_limit_of_physical _ (actual_signedCellGrowth rh) F (actual_uniformPhysicalMoment rh hn) ht

#check actual_physical_broad_even
#check actual_physical_cell_moments
#check actual_uniformPhysicalMoment
#check actual_signed_limit_of_physical
#check actual_periodic_limit_of_physical
#print axioms actual_physical_broad_even
#print axioms actual_physical_cell_moments
#print axioms actual_uniformPhysicalMoment
#print axioms actual_signed_limit_of_physical
#print axioms actual_periodic_limit_of_physical
end Work2.Arithmetic
