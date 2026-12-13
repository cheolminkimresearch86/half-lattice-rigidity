module

public import Work2.ConditionalScale
public import Work2.CutoffApplication
public import Work2.SelfAveraging

@[expose] public section

/-! The positive-active-parity variance from the original point-process
hypotheses. The fourth order enters through the L² spatial pair mean. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped FourierTransform Topology
namespace Work2.Model
open Work2.Windows
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Config}

theorem active_variance_from_matches (hX : Measurable X) (hs : Stationary P X)
    (hu : UnitIntensity P X) (hm : LocalMoment P X 4)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported)
    (h₂ : Matches P X 2) (h₃ : Matches P X 3) (h₄ : Matches P X 4)
    (hp : occupationLaw P X (vacant 1) ≠ 0) :
    variance (occupationNat 0) (cond (occupationLaw P X) (vacant 1)) = 1/4 := by
  let Q := occupationLaw P X
  letI : IsProbabilityMeasure Q := occupationLaw_probability hX
  have hm₃ : LocalMoment P X 3 := hm.lower hX (by decide)
  have hc := pair_covariance_from_matches hX hs hu (hm.lower hX (by decide)) hl h₂
  apply conditional_variance_of_pair_tests Q (collision Q) (occupationLaw_invariant hX hs)
    (occupation_memLp_two hX hm₃) hc hp
  intro n
  let w := cutoffTest 0
  let f := cutoffTest n
  have hw : tsupport (𝓕 (w : ℝ → ℂ)) ⊆ Icc (-1) 1 := by
    apply (cutoffTest_band 0).trans
    obtain hr := cutoff_radius_lt_half 0
    exact Icc_subset_Icc (by linarith) (by linarith)
  let E := parityPreimage X
  have hE : MeasurableSet E := measurableSet_parityPreimage hX
  have hpos : 0 < P.real E := by
    change 0 < P.real (parityPreimage X)
    rw [parityPreimage_mass hX hs hm₃ (collision Q) hc]
    exact mul_pos (by norm_num) (ENNReal.toReal_pos hp (measure_ne_top Q _))
  have hlim := lattice_conditional_pair_mean hX hs hu hm hl h₂ h₃ h₄ w f
    (cutoff_radius_lt_half n) hw (cutoffTest_band n) (cutoffTest_real 0) (cutoffTest_real n)
    (cutoffTest_integral 0) hE hpos
  let S := ∑' k : ℤ, sample n k * ((∫ N, (N 0:ℝ) * (N (2*k):ℝ) ∂cond Q (vacant 1)) - delta k)
  have hconst : Tendsto (fun L : ℝ =>
      (∫ ω in E, (spatialPair w f L (X ω)).re ∂P)/P.real E) atTop (𝓝 S) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    have hL' : 0<L := by linarith
    have hh := cutoff_pair_conditional_at_scale hX hs hu hm₃ hl h₂ hp w hw
      (cutoffTest_integral 0) n L hL' hL
    simpa only [spatialPair,dif_pos hL'] using hh.symm
  exact (tendsto_nhds_unique hconst hlim).trans (cutoff_reference_value n)

#print axioms active_variance_from_matches
end Work2.Model
