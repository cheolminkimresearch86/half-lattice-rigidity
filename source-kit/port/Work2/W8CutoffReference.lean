module

public import Work2.W8Cutoffs
public import Work2.ConditionalMass

@[expose] public section

/-! A quantitative form of the dominated-convergence computation in Section 5.
The integral missing from the unit interval is exactly 4γ and its triangular
weight is between zero and one. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Work2.Cutoffs

theorem inner_le_halfbox {γ : ℝ} (K : Kernel γ) (hγ : 0 ≤ γ) (x : ℝ) :
    inner K x ≤ box (1/2) x := by
  by_cases h : x ∈ Icc (-(1/2):ℝ) (1/2)
  · rw [box,indicator_of_mem h]
    exact window_le_one K (1/2-2*γ) x
  · have hi : x ∉ tsupport (inner K) := by
      intro hi; obtain ⟨hl,hr⟩ := inner_support K hi
      exact h ⟨by linarith, by linarith⟩
    rw [box,indicator_of_notMem h,image_eq_zero_of_notMem_tsupport hi]

theorem weighted_halfbox :
    (∫ x, (1-|x|)*box (1/2) x) = 3/4 := by
  let B := Icc (-(1/2):ℝ) (1/2)
  have he (x : ℝ) : (1-|x|)*box (1/2) x = B.indicator (fun x => 1-|x|) x := by
    by_cases h : x ∈ B
    · simp only [B,box,indicator_of_mem (show x ∈ Icc (-(1/2):ℝ) (1/2) from h),Pi.one_apply,mul_one]
    · simp only [B,box,indicator_of_notMem (show x ∉ Icc (-(1/2):ℝ) (1/2) from h),mul_zero]
  have hA : (∫ x in B, |x|) = 1/4 := by
    have h := Work2.Windows.triangle_mass_interior
    change (∫ x in Icc (-(1/2):ℝ) (1/2), |x|) = 1/4
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x:ℝ => abs_nonneg x)) continuous_abs.aestronglyMeasurable]
    simpa [Work2.Windows.triangleDensity,measureReal_def,withDensity_apply,measurableSet_Ioo] using! h
  simp_rw [he]
  rw [integral_indicator measurableSet_Icc,integral_sub]
  · rw [hA]
    norm_num [B,integral_const,measureReal_def,Real.volume_Icc]
  · exact (integrableOn_const measure_Icc_lt_top.ne)
  · exact continuous_abs.continuousOn.integrableOn_compact isCompact_Icc

private theorem integrable_weighted {f : ℝ → ℝ} (hf : Integrable f)
    (hs : ∀ x, f x ≠ 0 → |x| ≤ 1/2) : Integrable (fun x => (1-|x|)*f x) := by
  apply hf.norm.mono' ((continuous_const.sub continuous_abs).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  apply ae_of_all
  intro x
  by_cases h : f x = 0
  · simp [h]
  change ‖(1-|x|)*f x‖ ≤ ‖f x‖
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [hs x h, abs_nonneg x]

theorem inner_reference_error {γ : ℝ} (K : Kernel γ) (hγ₀ : 0 ≤ γ) (hγ : γ < 1/8) :
    |(inner K 0 - ∫ x, (1-|x|)*inner K x) - 1/4| ≤ 4*γ := by
  let a := box (1/2)
  let b := inner K
  have ha : Integrable a := box_integrable _
  have hb : Integrable b := window_integrable K _
  have hba : ∀ x, b x ≤ a x := inner_le_halfbox K hγ₀
  have hsa (x : ℝ) (hx : a x ≠ 0) : |x| ≤ 1/2 := by
    apply abs_le.mpr
    by_contra h
    exact hx (indicator_of_notMem (show x ∉ Icc (-(1/2):ℝ) (1/2) from h) _)
  have hsb (x : ℝ) (hx : b x ≠ 0) : |x| ≤ 1/2 := by
    have h := inner_support K (subset_tsupport _ hx)
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hwA := integrable_weighted ha hsa
  have hwB := integrable_weighted hb hsb
  have hbetween (x : ℝ) : 0 ≤ (1-|x|)*a x - (1-|x|)*b x ∧
      (1-|x|)*a x - (1-|x|)*b x ≤ a x-b x := by
    by_cases h : a x = 0
    · have hb0 : b x = 0 := le_antisymm ((hba x).trans h.le) (window_nonneg K _ x)
      simp [h,hb0]
    · have h0 : 0 ≤ 1-|x| := by linarith [hsa x h]
      rw [← mul_sub]
      exact ⟨mul_nonneg h0 (sub_nonneg.mpr (hba x)),
        mul_le_of_le_one_left (sub_nonneg.mpr (hba x)) (by linarith [abs_nonneg x])⟩
  have hlo : 0 ≤ ∫ x, (1-|x|)*a x - (1-|x|)*b x := integral_nonneg (fun x => (hbetween x).1)
  have hup : (∫ x, (1-|x|)*a x - (1-|x|)*b x) ≤ ∫ x, a x-b x := integral_mono (hwA.sub hwB) (ha.sub hb) (fun x => (hbetween x).2)
  rw [integral_sub hwA hwB] at hlo hup
  rw [integral_sub ha hb] at hup
  dsimp only [a,b,inner] at hup
  rw [box_integral _ (by norm_num),window_integral K _ (by linarith)] at hup
  dsimp only [a,b] at hlo
  rw [weighted_halfbox] at hlo hup
  change 3/4 - (∫ x, (1-|x|)*inner K x) ≤ _ at hup
  rw [inner_zero K hγ]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms weighted_halfbox
#print axioms inner_reference_error
end Work2.Cutoffs
