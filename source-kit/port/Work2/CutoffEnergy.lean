module

public import Work2.ConditionalSampling
public import Work2.ConditionalReference

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! The unit-grid cutoff samples approximate the Kronecker delta in square
sum. The proof multiplies the Poisson cosine series by the frequency bump
and integrates on the fundamental interval. -/

open MeasureTheory Filter Set
open scoped Topology FourierTransform
namespace Work2.Windows

noncomputable def sample (n : ℕ) (k : ℤ) : ℝ := (cutoffTest n k).re
def delta (k : ℤ) : ℝ := if k=0 then 1 else 0

theorem summable_sample (n : ℕ) : Summable (sample n) := by
  have h := summable_of_isBigO (Real.summable_abs_int_rpow (b := 2) (by norm_num))
    (((cutoffTest n).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  exact (Complex.reCLM.hasSum (by simpa [Function.comp_def] using h.hasSum)).summable

theorem sample_total (n : ℕ) : ∑' k, sample n k = 1 := by
  have h := sampled_cosine_cutoff n 0 (by constructor <;> norm_num)
  have h0 : spectralCutoff n 0 = 1 := (spectralCutoff n).one_of_mem_closedBall
    (Metric.mem_closedBall_self (spectralCutoff n).rIn_pos.le)
  simpa [sample,h0] using h

theorem sample_fourier_coefficient (n : ℕ) (k : ℤ) :
    sample n k = ∫ t, spectralCutoff n t * Real.cos ((k:ℝ)*(2*Real.pi*t)) ∂boxLaw := by
  have h := fourier_cutoffTransform n k
  rw [Real.fourier_real_eq_integral_exp_smul] at h
  rw [sample, ← h, ← RCLike.re_eq_complex_re, ← integral_re]
  · rw [boxLaw, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · apply integral_congr_ae
      apply ae_of_all
      intro t
      change (Complex.exp _ * (spectralCutoff n t:ℂ)).re = _
      rw [Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,Complex.exp_ofReal_mul_I_re]
      have hh : -2 * Real.pi * t * (k:ℝ) = -((k:ℝ)*(2*Real.pi*t)) := by ring
      rw [hh,Real.cos_neg,Complex.ofReal_re]
      ring
    · intro t ht
      have hz : spectralCutoff n t = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => ht (spectralCutoff_strict n h))
      simp [hz]
  · apply (cutoffTransform n).integrable.norm.mono'
    · apply Measurable.aestronglyMeasurable; fun_prop
    · exact ae_of_all _ fun t => by simp [Complex.norm_exp]

theorem sample_zero_limit : Tendsto (fun n => sample n 0) atTop (𝓝 1) := by
  have h := integrals_cutoff_tendsto boxLaw
  have hB : boxLaw.real openBand = 1 := by
    simp [measureReal_def, boxLaw,Measure.restrict_apply measurableSet_Ioo,openBand,Real.volume_Ioo]
    norm_num
  simp only [sample_fourier_coefficient, Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
  change Tendsto _ atTop (𝓝 (boxLaw.real openBand)) at h
  rwa [hB] at h

theorem sample_energy (n : ℕ) :
    (∑' k, (sample n k)^2) = ∫ t, (spectralCutoff n t)^2 ∂boxLaw := by
  let G (k : ℤ) (t : ℝ) := (spectralCutoff n t * (sample n k * Real.cos ((k:ℝ)*(2*Real.pi*t))))
  have hb (k : ℤ) (t : ℝ) : ‖G k t‖ ≤ ‖sample n k‖ := by
    dsimp only [G]
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (spectralCutoff n).nonneg]
    exact (mul_le_of_le_one_left (by positivity) (spectralCutoff n).le_one).trans
      (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _))
  have hi (k : ℤ) : Integrable (G k) boxLaw :=
    (integrable_const _).mono' (by apply Measurable.aestronglyMeasurable; dsimp [G]; apply (spectralCutoff n).continuous.measurable.mul; fun_prop)
      (ae_of_all _ (hb k))
  have hs : Summable (fun k => ∫ t, ‖G k t‖ ∂boxLaw) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (f := fun k => ‖sample n k‖) _ (summable_sample n).norm
    intro k
    simpa using integral_mono (hi k).norm (integrable_const (μ := boxLaw) _) (hb k)
  have hiG (k : ℤ) : (∫ t, G k t ∂boxLaw) = (sample n k)^2 := by
    have hh (t : ℝ) : G k t = sample n k * (spectralCutoff n t * Real.cos ((k:ℝ)*(2*Real.pi*t))) := by
      dsimp [G]; ring
    simp_rw [hh,integral_const_mul,← sample_fourier_coefficient, sq]
  simp_rw [← hiG]
  rw [integral_tsum_of_summable_integral_norm hi hs]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) (s := openBand) measurableSet_Ioo] with t ht
  simp only [G,tsum_mul_left,sampled_cosine_cutoff n t (Ioo_subset_Icc_self ht),sample]
  ring

theorem summable_sample_square (n : ℕ) : Summable (fun k => (sample n k)^2) := by
  let C := ∑' j, ‖sample n j‖
  apply Summable.of_norm_bounded ((summable_sample n).norm.mul_left C)
  intro k
  rw [norm_pow,sq]
  exact mul_le_mul_of_nonneg_right ((summable_sample n).norm.le_tsum k (fun _ _ => norm_nonneg _)) (norm_nonneg _)

theorem summable_delta : Summable delta := by
  exact summable_of_ne_finset_zero (s := {0}) (fun k hk => by simpa [delta] using (if_neg (by simpa using hk) : (if k=0 then (1:ℝ) else 0)=0))

theorem cutoff_residual_total (n : ℕ) : (∑' k, (sample n k - delta k)) = 0 := by
  rw [(summable_sample n).tsum_sub summable_delta, sample_total]
  simp [delta]

theorem cutoff_residual_energy (n : ℕ) :
    (∑' k, (sample n k-delta k)^2) = (∫ t, (spectralCutoff n t)^2 ∂boxLaw) - 2*sample n 0 + 1 := by
  let D : ℤ → ℝ := fun k => if k=0 then 1-2*sample n 0 else 0
  have hd : Summable D := summable_of_ne_finset_zero (s := {0}) (fun k hk => by simp [D,show k≠0 by simpa using hk])
  have hh (k : ℤ) : (sample n k-delta k)^2 = (sample n k)^2 + D k := by
    by_cases hk : k=0
    · subst k; simp [delta,D]; ring
    · simp [delta,D,hk]
  simp_rw [hh]
  rw [(summable_sample_square n).tsum_add hd,sample_energy]
  simp [D]; ring

theorem cutoff_residual_energy_limit :
    Tendsto (fun n => ∑' k, (sample n k-delta k)^2) atTop (𝓝 0) := by
  have hlim := tendsto_integral_of_dominated_convergence (μ := boxLaw)
    (F := fun n (t : ℝ) => (spectralCutoff n t)^2) (f := fun _ => (1:ℝ)) (fun _ => (1:ℝ))
    (fun n => ((spectralCutoff n).continuous.pow 2).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (fun t => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (spectralCutoff n).nonneg (spectralCutoff n).le_one))
    (by
      filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) (s := openBand) measurableSet_Ioo] with t ht
      change t ∈ Ioo (-(1/2):ℝ) (1/2) at ht
      have h := (cutoff_tendsto_indicator t).pow 2
      rw [Set.indicator_of_mem ht] at h
      simpa using h)
  simp only [integral_const,show boxLaw.real Set.univ = 1 by simp [measureReal_def],one_smul] at hlim
  simp_rw [cutoff_residual_energy]
  convert (hlim.sub (sample_zero_limit.const_mul 2)).add_const 1 using 2 <;> norm_num

#print axioms cutoff_residual_total
#print axioms cutoff_residual_energy
#print axioms cutoff_residual_energy_limit
#print axioms sample_total
#print axioms sample_fourier_coefficient
#print axioms sample_zero_limit
#print axioms sample_energy
end Work2.Windows
