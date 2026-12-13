module

public import Work2.ConditionalQuarter
public import Work2.SpatialPair

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! The cutoff functions satisfy every reality, width and normalization
condition needed in the fourth-moment application. -/
open MeasureTheory Set Metric
open scoped FourierTransform
namespace Work2.Windows

theorem cutoff_radius_lt_half (n : ℕ) : (spectralCutoff n).rOut < 1/2 := by
  dsimp [spectralCutoff]
  have h : 0 < 1/((n:ℝ)+1) := by positivity
  linarith

theorem cutoffTest_band (n : ℕ) : tsupport (𝓕 (cutoffTest n : ℝ → ℂ)) ⊆
    Icc (-(spectralCutoff n).rOut) (spectralCutoff n).rOut := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have h' : spectralCutoff n t ≠ 0 := by
    intro hz
    apply ht
    change (𝓕 (cutoffTest n)) t = 0
    rw [fourier_cutoffTest,hz,Complex.ofReal_zero]
  have hh := subset_tsupport _ h'
  rw [(spectralCutoff n).tsupport_eq,Real.closedBall_eq_Icc] at hh
  simpa using hh

theorem cutoffTest_integral (n : ℕ) : (∫ t, cutoffTest n t) = 1 := by
  have h := cutoff_inverse_pairing n 0
  have h0 := (spectralCutoff n).one_of_mem_closedBall
    (Metric.mem_closedBall_self (spectralCutoff n).rIn_pos.le)
  simpa [modulation,h0] using h

theorem cutoff_reference_value (n : ℕ) : pairReferenceValue (cutoffTest n) =
    (∫ x, cutoffTest n x * (1 - (sineKernel x:ℂ)^2)).re := by
  have hI : Integrable (fun x => cutoffTest n x * (1-(sineKernel x:ℂ)^2)) := by
    have hS : Integrable (fun x => cutoffTest n x * (sineKernel x:ℂ)^2) := by
      apply (cutoffTest n).integrable.norm.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
      apply ae_of_all
      intro x
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one _))
    simpa only [mul_sub,mul_one] using! (cutoffTest n).integrable.sub hS
  rw [← RCLike.re_eq_complex_re, ← integral_re hI]
  unfold pairReferenceValue
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change _ = (cutoffTest n t * (1 - (sineKernel t:ℂ)^2)).re
  have hh : (1-(sineKernel t:ℂ)^2) = ((1-(sineKernel t)^2:ℝ):ℂ) := by push_cast; rfl
  rw [hh,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

#print axioms cutoffTest_band
#print axioms cutoff_reference_value
end Work2.Windows
