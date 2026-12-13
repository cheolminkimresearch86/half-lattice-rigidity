module

public import Work2.W8PositiveSquare
public import Work2.W8AnchorIntensity

@[expose] public section

/-! First moments and absolute square-integrability for the actual
weighted label sums in the probability estimate. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory ComplexConjugate
namespace Work2.W8
open Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

private theorem integrable_kernel_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} {K : Ω → Measure ℝ} (hK : Measurable K) (hg : Integrable g (P.bind K)) :
    Integrable (fun ω => ∫x,g x ∂K ω) P := by
  let κ : Kernel Ω ℝ := ⟨K,hK⟩
  change Integrable g (κ ∘ₘ P) at hg
  rw [Measure.comp_eq_comp_const_apply] at hg
  exact hg.integral_comp

theorem linear_statistic_campbell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 1)
    {g : ℝ → E} (hg : Integrable g) :
    Integrable (fun ω => ∑' l : (X ω).Label, g l.1) P ∧
    (∫ω,∑' l : (X ω).Label, g l.1 ∂P) = (processIntensity P X).toReal • (∫x,g x) := by
  let K (ω : Ω) := (X ω).countingMeasure
  have hK : Measurable K := Config.measurable_countingMeasure.comp hX
  have hg' : Integrable g (P.bind K) := by
    rw [show P.bind K=(processIntensity P X) • volume from meanMeasure_eq_intensity hX hs hm]
    exact hg.smul_measure (processIntensity_ne_top hm)
  have he : (fun ω => ∫ x,g x ∂K ω) =ᵐ[P] fun ω => ∑' l : (X ω).Label,g l.1 := by
    filter_upwards [ae_integrable_randomMeasure hK hg'] with ω h
    change Integrable g (X ω).countingMeasure at h
    change (∫x,g x ∂(X ω).countingMeasure) = _
    rw [Config.countingMeasure_eq_labelSum] at h ⊢
    rw [integral_sum_measure h]
    simp only [integral_dirac]
  refine ⟨(integrable_kernel_integral hK hg').congr he,?_⟩
  rw [←integral_congr_ae he,←integral_randomMeasure hK hg',
    show P.bind K = (processIntensity P X) • volume from meanMeasure_eq_intensity hX hs hm,integral_smul_measure]

private theorem enorm_sum_square_le {ι : Type*} (f : ι → ℂ) (h : Summable (fun i => ‖f i‖)) :
    ‖(‖∑' i,f i‖^2 : ℝ)‖ₑ ≤ ∑' p : ι×ι, ‖f p.1‖ₑ*‖f p.2‖ₑ := by
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
  have he : (∑' i, ‖f i‖ₑ) = ENNReal.ofReal (∑' i, ‖f i‖) := by
    simpa only [ofReal_norm_eq_enorm] using! (ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg (f i)) h).symm
  rw [he,←sq,←ENNReal.ofReal_pow (tsum_nonneg (fun i => norm_nonneg (f i))),
    ←ofReal_norm_eq_enorm,Real.norm_of_nonneg (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm h) 2)

theorem window_square_integrable [IsFiniteMeasure P]
    (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {g : ℝ → ℂ} (hc : Measurable g) (hg : Integrable g) (he : HasCellEnvelope g) :
    Integrable (fun ω => ‖∑' l : (X ω).Label,g l.1‖^2) P := by
  have hm1 : LocalMoment P X 1 := hm.lower hX (by decide)
  have hw : Integrable (fun ω => ∑' l : (X ω).Label,g l.1) P := (linear_statistic_campbell hX hs hm1 hg).1
  refine ⟨hw.aestronglyMeasurable.norm.pow 2,?_⟩
  let g₂ := fun z : ℝ×ℝ => conj (g z.1)*g (z.1+z.2)
  have hi : Integrable g₂ (rawAnchorLaw P X) := by
    rw [rawAnchorLaw_eq_prod hX hs hm];exact integrable_pairWindow hX hs hm hc hg he
  have hgm : Measurable g₂ := (Complex.continuous_conj.measurable.comp (hc.comp measurable_fst)).mul (hc.comp (measurable_fst.add measurable_snd))
  have H := lintegral_rawAnchorLaw (P:=P) hX hgm.enorm
  have hh : (∫⁻ z, ‖g₂ z‖ₑ ∂rawAnchorLaw P X)<∞ := hi.hasFiniteIntegral
  rw [H] at hh
  apply lt_of_le_of_lt _ hh
  apply lintegral_mono_ae
  filter_upwards [ae_summable_window hX hs hm hc hg he] with ω hω
  simpa only [g₂,add_sub_cancel,enorm_mul,RCLike.enorm_conj] using! enorm_sum_square_le (fun l : (X ω).Label => g l.1) hω

#print axioms linear_statistic_campbell
#print axioms window_square_integrable
end Work2.W8
