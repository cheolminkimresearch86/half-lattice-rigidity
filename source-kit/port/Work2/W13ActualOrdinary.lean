module

public import Work2.W13PhysicalOrdinary
public import Work2.W13PhysicalUniform

@[expose] public section

/-! The actual zeta specialization of the height-smoothed ordinary moment
statement. The zero order is included so that no nonempty-label convention
is needed when taking finite subsets. -/
noncomputable section
open Filter MeasureTheory Set
open scoped FourierTransform Topology ContDiff
namespace Work2.Arithmetic
open CountBridge

theorem uniformPhysicalMoment_zero (h : normalizedCounting) : UniformPhysicalMoment h 0 := by
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  simp only [physicalMeanWeight,physicalWeight,pow_zero,setIntegral_const,smul_eq_mul,mul_one]
  rw [measureReal_def,Real.volume_Ioc,show 2*T-T=T by ring,ENNReal.toReal_ofReal ht.le,div_self ht.ne']

theorem actual_uniformPhysicalMoment_all (rh : RiemannHypothesis) (n : ℕ) :
    UniformPhysicalMoment (actual_normalizedCounting rh) n := by
  cases n with
  | zero => exact uniformPhysicalMoment_zero _
  | succ n => exact actual_uniformPhysicalMoment rh (Nat.succ_pos n)

theorem actual_smoothed_physical_ordinary_frequency (rh : RiemannHypothesis)
    {A : Type*} [Fintype A] [DecidableEq A] (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ)
    (hb : ∀ i, 0 ≤ b i) (ht : (∑ i,b i) < 2)
    (hs : ∀ i,tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Icc (-b i) (b i))
    {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (hsupp : tsupport w ⊆ Icc 1 2) :
    Tendsto (fun T : ℝ => (T:ℂ)⁻¹ * (∫ x : ℝ, w (x/T) *
      ∏ i, physicalZeroStatistic (actual_normalizedCounting rh) (g i) x T))
      atTop (𝓝 (sineOrdinaryFrequencyMoment (fun i => ∫ y, g i y)
        (fun i => 𝓕 (g i : ℝ → ℂ)) * (∫ y : ℝ,w y))) :=
  smoothed_physical_ordinary_frequency _ (Weil.Native.actualTranslatedExplicitFormula rh)
    (actual_uniformPhysicalMoment_all rh _) b g hb ht hs hw hc hsupp

#check actual_uniformPhysicalMoment_all
#print axioms actual_uniformPhysicalMoment_all
#check actual_smoothed_physical_ordinary_frequency
#print axioms actual_smoothed_physical_ordinary_frequency

end Work2.Arithmetic
