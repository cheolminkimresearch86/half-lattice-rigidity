module

public import Work2.BoxArea
public import Work2.FrequencyCutoff
public import Work2.PairReference

@[expose] public section

/-! Sine reference for the countable unit-grid cutoff family. The square
of the sinc kernel is a two-box Fourier integral. Restricting the sum
of the two frequencies to the unit band leaves area 3/4. -/
open MeasureTheory Filter Set
open scoped FourierTransform Topology
namespace Work2.Windows

private theorem box_wave (x : ℝ) : (∫ u, modulation u x ∂boxLaw) = (sineKernel x : ℂ) := by
  rw [boxLaw,openBand,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact Work2.box_modulation x

private theorem double_box_wave (x : ℝ) :
    (∫ z : ℝ × ℝ, modulation (z.1+z.2) x ∂boxLaw.prod boxLaw) = (sineKernel x : ℂ)^2 := by
  have hw (z : ℝ × ℝ) : modulation (z.1+z.2) x = modulation z.1 x * modulation z.2 x := by
    unfold modulation
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  simp_rw [hw]
  rw [integral_prod_mul (fun t => modulation t x) (fun t => modulation t x), box_wave, sq]

theorem cutoff_inverse_pairing (n : ℕ) (t : ℝ) :
    (∫ x, cutoffTest n x * modulation t x) = (spectralCutoff n t : ℂ) := by
  have h := fourier_cutoffTest n (-t)
  rw [(spectralCutoff n).neg,SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul] at h
  rw [← h]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change cutoffTest n x * modulation t x = _ • cutoffTest n x
  rw [smul_eq_mul,mul_comm]
  congr 1
  unfold modulation
  congr 1
  push_cast; ring

theorem sine_square_cutoff (n : ℕ) :
    (∫ x, cutoffTest n x * (sineKernel x:ℂ)^2) =
      ∫ z : ℝ × ℝ, (spectralCutoff n (z.1+z.2) : ℂ) ∂boxLaw.prod boxLaw := by
  let G := fun (x : ℝ) (z : ℝ × ℝ) => cutoffTest n x * modulation (z.1+z.2) x
  have hint : Integrable (Function.uncurry G) (volume.prod (boxLaw.prod boxLaw)) := by
    apply ((cutoffTest n).integrable.norm.mul_prod
      (integrable_const (μ := boxLaw.prod boxLaw) (1:ℝ))).mono'
    · apply Measurable.aestronglyMeasurable
      dsimp [Function.uncurry,G,modulation]; fun_prop
    · exact ae_of_all _ fun x => by simp [Function.uncurry,G,modulation,Complex.norm_exp]
  calc
    _ = ∫ x, ∫ z : ℝ × ℝ, G x z ∂boxLaw.prod boxLaw := by
      simp [G,integral_const_mul,double_box_wave]
    _ = ∫ z : ℝ × ℝ, (∫ x, G x z) ∂boxLaw.prod boxLaw := integral_integral_swap hint
    _ = _ := by simp [G,cutoff_inverse_pairing]

theorem sine_square_cutoff_limit :
    Tendsto (fun n => ∫ x, cutoffTest n x * (sineKernel x:ℂ)^2) atTop (𝓝 (3/4:ℂ)) := by
  have h := tendsto_integral_of_dominated_convergence (μ := boxLaw.prod boxLaw)
    (F := fun n (z : ℝ × ℝ) => spectralCutoff n (z.1+z.2))
    (f := fun z => openBand.indicator (1 : ℝ → ℝ) (z.1+z.2)) (fun _ => (1:ℝ))
    (fun n => ((spectralCutoff n).continuous.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (spectralCutoff n).nonneg]; exact (spectralCutoff n).le_one)
    (ae_of_all _ fun z => cutoff_tendsto_indicator (z.1+z.2))
  change Tendsto _ atTop (𝓝 (∫ z : ℝ × ℝ, openBand.indicator (fun _ => (1:ℝ)) (z.1+z.2)
    ∂boxLaw.prod boxLaw)) at h
  rw [box_sum_probability] at h
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  simp_rw [sine_square_cutoff, integral_complex_ofReal]
  simpa [Function.comp_def] using hc

#print axioms cutoff_inverse_pairing
#print axioms sine_square_cutoff
#print axioms sine_square_cutoff_limit
end Work2.Windows
