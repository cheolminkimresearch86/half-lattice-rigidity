module

public import Work2.W13PhysicalProduct

@[expose] public section

/-! The uniform physical cell moment absorbs every product-error term.
Smooth tests are supported on [1,2]. Both endpoints are harmless since
the height average uses Lebesgue measure. -/
noncomputable section
open Finset Filter MeasureTheory Set
open scoped FourierTransform Topology ContDiff
namespace Work2.Arithmetic

theorem smooth_height_restrict (f w : ℝ → ℂ) {T : ℝ} (hT : 0 < T)
    (hsupp : tsupport w ⊆ Set.Icc 1 2) :
    (∫ x : ℝ,w (x/T)*f x) = ∫ x in Set.Ioc T (2*T),w (x/T)*f x := by
  rw [←integral_Icc_eq_integral_Ioc]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : x/T ∉ tsupport w := by
    intro h
    obtain ⟨hl,hr⟩ := hsupp h
    exact hx ⟨(one_le_div hT).mp hl,(div_le_iff₀ hT).mp hr⟩
  rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]

theorem smooth_height_error (h : normalizedCounting) (n : ℕ) {T : ℝ} (ht : 1 < T)
    {w f p : ℝ → ℂ} (hw : Continuous w) (hc : HasCompactSupport w)
    (hsupp : tsupport w ⊆ Set.Icc 1 2) (hf : Measurable f) (hp : Continuous p)
    {C K : ℝ} (hC : ∀ x, ‖w x‖ ≤ C) (hK : 0 ≤ K)
    (he : ∀ x ∈ Set.Ioc T (2*T), ‖f x - p x‖ ≤ K/Real.log T * (1 + physicalWeight h n T x)) :
    ‖(T:ℂ)⁻¹ * (∫ x : ℝ,w (x/T)*f x) - (T:ℂ)⁻¹ * (∫ x : ℝ,w (x/T)*p x)‖ ≤
    C*K/Real.log T * (1 + physicalMeanWeight h n T) := by
  have hT := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hC₀ := (norm_nonneg _).trans (hC 0)
  let I := Set.Ioc T (2*T)
  let F (x : ℝ) := w (x/T)*f x
  let P (x : ℝ) := w (x/T)*p x
  let E (x : ℝ) := C*K/Real.log T * (1 + physicalWeight h n T x)
  letI : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hiW := (physical_integrable h (0:SchwartzMap (Model.Coordinates n) ℂ) ht).2
  have hi₁ : IntegrableOn (fun _ => (1:ℝ)) I := integrable_const _
  have hiE : IntegrableOn E I := (hi₁.add hiW).const_mul _
  have hle : ∀ᵐ x ∂volume.restrict I, ‖F x-P x‖ ≤ E x := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=I) measurableSet_Ioc] with x hx
    unfold F P E
    rw [←mul_sub,norm_mul]
    exact (mul_le_mul (hC _) (he x hx) (norm_nonneg _) hC₀).trans_eq (by ring)
  have hP : IntegrableOn P I := (integrable_smoothed_product hT.ne' hw hc hp).integrableOn
  have hF : Measurable F := (hw.measurable.comp (measurable_id.div_const _)).mul hf
  have hmP : Measurable P := (hw.measurable.comp (measurable_id.div_const _)).mul hp.measurable
  have hiD : IntegrableOn (fun x => F x - P x) I :=
    hiE.mono' (hF.sub hmP).aestronglyMeasurable hle
  have hiF : IntegrableOn F I := by
    have hh := hiD.add hP
    simpa only [Pi.add_def,sub_add_cancel] using! hh
  have hh := norm_integral_le_of_norm_le (f:=fun x => F x - P x) hiE hle
  have hvol : volume.real I = T := by
    rw [measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤2*T-T)]
    ring
  have hIE : (∫ x in I,E x) = C*K/Real.log T * (T + ∫ x in I,physicalWeight h n T x) := by
    unfold E
    rw [integral_const_mul,integral_add hi₁ hiW,setIntegral_const,hvol,smul_eq_mul,mul_one]
  rw [smooth_height_restrict f w hT hsupp,smooth_height_restrict p w hT hsupp,←mul_sub]
  change ‖(T:ℂ)⁻¹ * ((∫ x in I,F x) - ∫ x in I,P x)‖ ≤ _
  rw [←integral_sub hiF hP,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT]
  refine (mul_le_mul_of_nonneg_left (hh.trans_eq hIE) (inv_nonneg.mpr hT.le)).trans_eq ?_
  unfold physicalMeanWeight
  dsimp [I]
  field_simp
  <;> ring

variable {A : Type*} [Fintype A]

theorem smoothed_physical_ordinary_error (h : normalizedCounting) (he : TranslatedExplicitFormula h)
    (hm : UniformPhysicalMoment h (Fintype.card A)) (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ)
    (hb : ∀ i, 0 ≤ b i) (hs : ∀ i,tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i))
    {w : ℝ → ℂ} (hw : Continuous w) (hc : HasCompactSupport w) (hsupp : tsupport w ⊆ Set.Icc 1 2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop,
    ‖(T:ℂ)⁻¹ * (∫ x : ℝ,w (x/T) * ∏ i,physicalZeroStatistic h (g i) x T) -
      (T:ℂ)⁻¹ * (∫ x : ℝ,w (x/T) * ∏ i,physicalPrimeApprox (g i) T x)‖ ≤ D / Real.log T := by
  obtain ⟨K,hK,hpoint⟩ := physical_ordinary_error h he b g hb hs
  obtain ⟨B,hB,hmean⟩ := hm
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hw
  have hC₀ := (norm_nonneg _).trans (hC 0)
  refine ⟨C*K*(1+B),by positivity,?_⟩
  filter_upwards [hmean,eventually_ge_atTop (Real.exp 7),eventually_gt_atTop (1:ℝ)] with T hm' ht ht'
  have hl := Real.log_pos ht'
  have hf : Measurable (fun x => ∏ i,physicalZeroStatistic h (g i) x T) :=
    Finset.measurable_prod _ (fun i _ => physicalZeroStatistic_measurable h (g i) ht')
  have hp : Continuous (fun x => ∏ i,physicalPrimeApprox (g i) T x) :=
    continuous_finsetProd _ (fun i _ => continuous_const.add
      (primeSeries_continuous_of_band ht' _ ((subset_tsupport _).trans (hs i))))
  refine (smooth_height_error h _ ht' hw hc hsupp hf hp hC hK (hpoint T ht)).trans ?_
  rw [mul_div_right_comm (C*K) (1+B)]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hm' 1) (by positivity)

variable [DecidableEq A]

/-- Smoothed mixed ordinary moments of the physical signed zeros.
This statement is prior to both removal of the height smoothing and
inclusion-exclusion on the occurrence labels. -/
theorem smoothed_physical_ordinary_frequency (h : normalizedCounting) (he : TranslatedExplicitFormula h)
    (hm : UniformPhysicalMoment h (Fintype.card A)) (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ)
    (hb : ∀ i, 0 ≤ b i) (ht : (∑ i,b i) < 2)
    (hs : ∀ i,tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i))
    {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (hsupp : tsupport w ⊆ Set.Icc 1 2) :
    Tendsto (fun T : ℝ => (T:ℂ)⁻¹ * (∫ x : ℝ, w (x/T) * ∏ i, physicalZeroStatistic h (g i) x T))
      atTop (𝓝 (sineOrdinaryFrequencyMoment (fun i => ∫ y, g i y)
        (fun i => 𝓕 (g i : ℝ → ℂ)) * (∫ y : ℝ,w y))) := by
  obtain ⟨D,_,hD⟩ := smoothed_physical_ordinary_error h he hm b g hb hs hw.continuous hc hsupp
  have H := prime_series_ordinary_frequency b g hb ht hs hw hc
  let F (T : ℝ) := (T:ℂ)⁻¹ * (∫ x : ℝ,w (x/T) * ∏ i,physicalZeroStatistic h (g i) x T)
  let P (T : ℝ) := (T:ℂ)⁻¹ * (∫ x : ℝ,w (x/T) * ∏ i,physicalPrimeApprox (g i) T x)
  have hdiff : Tendsto (fun T => F T-P T) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      hD (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop))
  have hh : Tendsto P atTop (𝓝 _) := H
  simpa only [sub_add_cancel,zero_add] using! hdiff.add hh

#print axioms smooth_height_error
#print axioms smoothed_physical_ordinary_error
#check smoothed_physical_ordinary_frequency
#print axioms smoothed_physical_ordinary_frequency

end Work2.Arithmetic
