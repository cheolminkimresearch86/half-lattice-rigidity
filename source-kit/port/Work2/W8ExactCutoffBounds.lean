module

public import Work2.W8CutoffReference
public import Work2.W8CutoffFourier
public import Work2.W8ExactMatching
public import Work2.W8PositiveSine

@[expose] public section

/-! The two numerical sine comparisons used in the direct conditional proof of Section 5. -/
open MeasureTheory Set
open scoped ContDiff
namespace Work2.Cutoffs

theorem inverse_eq_inverseWeight (g : ℝ → ℝ) : inverse g = W8.inverseWeight g := by
  funext x
  unfold inverse W8.inverseWeight
  apply integral_congr_ae
  exact ae_of_all _ (fun ξ => mul_comm _ _)

theorem physical_eq_inverseWeight {γ : ℝ} (K : Kernel γ) (hs : ContDiff ℝ ∞ K.density) (r : ℝ) :
    (physicalTest K hs r : ℝ → ℂ) = W8.inverseWeight (window K r) := by
  funext x; rw [physicalTest_apply,inverse_eq_inverseWeight]

theorem inner_reference_value {γ : ℝ} (K : Kernel γ) (hs : ContDiff ℝ ∞ K.density)
    (hγ₀ : 0 ≤ γ) (hγ : γ < 1/8) :
    |pairReferenceValue (physicalTest K hs (1/2-2*γ))-1/4| ≤ 4*γ := by
  let r := 1/2-2*γ
  let f := physicalTest K hs r
  have hfg : (f : ℝ → ℂ) = W8.inverseWeight (inner K) := physical_eq_inverseWeight K hs r
  have hi : Integrable (W8.inverseWeight (inner K)) := hfg ▸ f.integrable
  have hbi : Integrable (inner K) := window_integrable K r
  have hc : Continuous (inner K) := (window_smooth K hs r).continuous
  have hS : Integrable (fun x => f x * (sineKernel x:ℂ)^2) := by
    apply f.integrable.norm.mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
    exact ae_of_all _ (fun t => by
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one _)))
  have h₀ := W8.inverseWeight_forward hc hbi hi 0
  simp only [modulation, mul_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one,← hfg] at h₀  
  have h₂ := W8.sine_square_pairing hc hbi hi
  rw [← hfg] at h₂
  have htri (x : ℝ) : W8.overlap 1 x * inner K x = (1-|x|)*inner K x := by
    by_cases h : inner K x = 0
    · simp [h]
    obtain ⟨hl,hr⟩ := inner_support K (subset_tsupport _ h)
    have ha : |x| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    simp [W8.overlap,max_eq_left (sub_nonneg.mpr ha)]
  simp_rw [htri,integral_complex_ofReal] at h₂
  have hv : pairReferenceValue f = inner K 0 - ∫ ξ, (1-|ξ|)*inner K ξ := by
    rw [W8.pairReference_re]
    simp_rw [mul_sub,mul_one]
    rw [integral_sub f.integrable hS,h₀,h₂,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]
  change |pairReferenceValue f - 1/4| ≤ _
  rw [hv]
  exact inner_reference_error K hγ₀ hγ

theorem sine_pairing_difference_le {γ : ℝ} (K : Kernel γ) (hs : ContDiff ℝ ∞ K.density)
    (hγ₀ : 0 ≤ γ) (hγ : γ < 1/8) : W8.sinePairing (difference K) ≤ 4*γ := by
  have hc : Continuous (difference K) := (window_smooth K hs _).continuous.sub (window_smooth K hs _).continuous
  have he : W8.inverseWeight (difference K) = fun x =>
      physicalTest K hs (1/2) x - physicalTest K hs (1/2-2*γ) x := by
    funext x
    change W8.inverseWeight (fun ξ => edge K ξ - inner K ξ) x = _
    rw [W8.inverseWeight_sub (show Integrable (inner K) volume from window_integrable K (1/2-2*γ)) (show Integrable (edge K) volume from window_integrable K (1/2))]
    simp only [physicalTest_apply,inverse_eq_inverseWeight,edge,inner]
  have hi : Integrable (W8.inverseWeight (difference K)) := he ▸ ((physicalTest K hs _).integrable.sub (physicalTest K hs _).integrable)
  rw [W8.sinePairing_formula hc (difference_integrable K) hi, difference_zero_near K hγ₀ (by rw [abs_zero];linarith),zero_add,← difference_integral K hγ]
  have H : Integrable (fun x => difference K x * min |x| 1) := by
    apply (difference_integrable K).norm.mono'
    · exact (difference_integrable K).aestronglyMeasurable.mul (continuous_abs.min continuous_const).aestronglyMeasurable
    · apply ae_of_all;intro x
      rw [norm_mul,Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
      exact mul_le_of_le_one_right (norm_nonneg _) (min_le_right _ _)
  exact integral_mono H (difference_integrable K) (fun x => mul_le_of_le_one_right (difference_nonneg K hγ₀ _) (min_le_right _ _))

#print axioms inner_reference_value
#print axioms sine_pairing_difference_le
end Work2.Cutoffs
