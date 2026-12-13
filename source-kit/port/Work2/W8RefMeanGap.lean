module

public import Work2.W8QuantPhysical

@[expose] public section

/-! The two-label center as a difference integral against the scaled window autocorrelation. -/
noncomputable section
open MeasureTheory Set
namespace Work2.W8
open Model QuantWindows

set_option backward.isDefEq.respectTransparency false in
theorem refMean_gap_integral {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable f) {L : ℝ} (hL : 0<L) :
    refMean v f L = ∫ u, f u*(1-sineKernel u^2)*(∫ r, v r*v (r+u/L)) := by
  let G (z : ℝ × ℝ) := v (z.1/L)*v ((z.1+z.2)/L)*f z.2*sineDensity (pairChart z)
  have hm : Measurable G :=
    (((v_continuous.measurable.comp (measurable_fst.div_const _)).mul
      (v_continuous.measurable.comp ((measurable_fst.add measurable_snd).div_const _))).mul
        (hf.comp measurable_snd)).mul ((sineGram_det_measurable (fun i => measurable_pi_apply i)).comp pairChart.measurable)
  have hI : Integrable G := by
    apply ((v_integrable.abs.comp_div hL.ne').mul_prod hi.abs).mono' hm.aestronglyMeasurable
    filter_upwards with z
    simp only [G,Real.norm_eq_abs,abs_mul]
    apply (mul_le_of_le_one_right (by positivity) (abs_sineDensity_le_one _)).trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply mul_le_of_le_one_right (abs_nonneg _)
    rw [abs_of_nonneg (v_nonneg _)]
    exact v_le_one _
  have hρ (a u : ℝ) : sineDensity (pairChart (a,u)) = 1-sineKernel u^2 := by
    unfold sineDensity; rw [Matrix.det_fin_two]; simp [show a-(a+u) = -u by ring,sq]
  unfold refMean
  rw [←pairChart_preserving.integral_comp pairChart.measurableEmbedding]
  change (∫ z : ℝ × ℝ, weightedEdge v f L (pairChart z 0) (pairChart z 1)*sineDensity (pairChart z))/L=_
  simp only [weightedEdge,pairChart_zero,pairChart_one,add_sub_cancel_left]
  change (∫ z : ℝ × ℝ, G z)/L=_
  rw [show (∫ z : ℝ × ℝ, G z) = ∫ u : ℝ, ∫ a : ℝ, G (a,u) from integral_prod_symm G hI,←integral_div]
  apply integral_congr_ae
  filter_upwards with u
  have hd : (∫ a, v (a/L)*v (a/L+u/L)) = L*(∫ r, v r*v (r+u/L)) := by
    simpa only [abs_of_pos hL,smul_eq_mul] using
      Measure.integral_comp_div (fun a => v a*v (a+u/L)) L
  simp only [G,hρ,add_div]
  rw [integral_mul_const,integral_mul_const,hd]
  field_simp
  <;> ring

#print axioms refMean_gap_integral
end Work2.W8
