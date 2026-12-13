module

public import Work2.FrequencyCutoff
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Fourier.PoissonSummation

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Unit-grid Poisson summation for the countable conditional tests. The
conditional Herglotz moment is written as a cosine integral. All interchanges
of the infinite sum with its finite spectral measure are justified. -/

open MeasureTheory Filter Set
open scoped Topology FourierTransform
namespace Work2.Windows

private theorem cutoff_samples_summable (n : ℕ) : Summable (fun k : ℤ => cutoffTest n (k:ℝ)) := by
  have h := summable_of_isBigO (Real.summable_abs_int_rpow (b := 2) (by norm_num))
    (((cutoffTest n).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  simpa [Function.comp_def] using h

theorem fourier_cutoffTransform (n : ℕ) (x : ℝ) :
    𝓕 (cutoffTransform n : ℝ → ℂ) x = cutoffTest n x := by
  simp only [cutoffTest,FourierTransform.fourierCLE_symm_apply, SchwartzMap.fourierInv_coe]
  rw [Real.fourierInv_eq_fourier_comp_neg]
  refine congrArg (fun v : ℝ → ℂ => 𝓕 v x) ?_
  funext t
  change (spectralCutoff n t : ℂ) = (spectralCutoff n (-t) : ℂ)
  rw [(spectralCutoff n).neg]

theorem sampled_cosine_cutoff (n : ℕ) (t : ℝ) (ht : t ∈ Icc (-(1/2):ℝ) (1/2)) :
    (∑' k : ℤ, (cutoffTest n (k:ℝ)).re * Real.cos ((k:ℝ)*(2*Real.pi*t))) =
      spectralCutoff n t := by
  have hp := (cutoffTransform n).tsum_eq_tsum_fourier t
  change (∑' k : ℤ, cutoffTransform n (t+k)) =
    ∑' k : ℤ, 𝓕 (cutoffTransform n : ℝ → ℂ) k * fourier k (t : UnitAddCircle) at hp
  simp_rw [fourier_cutoffTransform] at hp
  rw [tsum_eq_single 0] at hp
  · simp only [Int.cast_zero,add_zero] at hp
    have hnorm (k : ℤ) : ‖cutoffTest n (k:ℝ) * fourier k (t : UnitAddCircle)‖
        = ‖cutoffTest n (k:ℝ)‖ := by rw [norm_mul,fourier_apply,Circle.norm_coe,mul_one]
    have hsum : Summable (fun k : ℤ => cutoffTest n (k:ℝ) * fourier k (t : UnitAddCircle)) :=
      (by simpa only [hnorm] using (cutoff_samples_summable n).norm : Summable
        (fun k : ℤ => ‖cutoffTest n (k:ℝ) * fourier k (t : UnitAddCircle)‖)).of_norm
    have hr := congrArg Complex.re hp.symm
    rw [Complex.re_tsum hsum] at hr
    change _ = spectralCutoff n t at hr
    rw [← hr]
    apply tsum_congr
    intro k
    have him : (cutoffTest n (k:ℝ)).im = 0 := by
      have hh := congrArg Complex.im (cutoffTest_real n (k:ℝ))
      change -(cutoffTest n (k:ℝ)).im = _ at hh
      linarith
    have hchar : fourier k (t : UnitAddCircle) =
        Complex.exp (((k:ℝ)*(2*Real.pi*t):ℝ) * Complex.I) := by
      rw [fourier_coe_apply]; push_cast; congr 1; ring
    rw [Complex.mul_re, him, zero_mul, sub_zero, hchar]
    rw [Complex.exp_ofReal_mul_I_re]
  · intro k hk
    change (spectralCutoff n (t+k) : ℂ) = 0
    apply Complex.ofReal_eq_zero.mpr
    apply image_eq_zero_of_notMem_tsupport
    intro h
    obtain ⟨hl,hr⟩ := spectralCutoff_strict n h
    have ht₁ := ht.1
    have ht₂ := ht.2
    have h₁ : (-1:ℝ) < k := by linarith
    have h₂ : (k:ℝ) < 1 := by linarith
    have h₁' : (-1:ℤ)<k := by exact_mod_cast h₁
    have h₂' : k<(1:ℤ) := by exact_mod_cast h₂
    omega

/-- Relate the sampled covariance pairing to the strict interior spectral test. -/
theorem integrated_cosine_cutoff (τ : Measure ℝ) [IsFiniteMeasure τ]
    (hsupp : ∀ᵐ t ∂τ, t ∈ Icc (-(1/2):ℝ) (1/2)) (n : ℕ) :
    (∑' k : ℤ, (cutoffTest n (k:ℝ)).re * ∫ t, Real.cos ((k:ℝ)*(2*Real.pi*t)) ∂τ) =
      ∫ t, spectralCutoff n t ∂τ := by
  let F := fun (k : ℤ) (t : ℝ) => (cutoffTest n (k:ℝ)).re * Real.cos ((k:ℝ)*(2*Real.pi*t))
  have hb (k : ℤ) (t : ℝ) : ‖F k t‖ ≤ ‖cutoffTest n k‖ := by
    change ‖_ * _‖ ≤ _
    rw [norm_mul]
    have hcos := Real.abs_cos_le_one ((k:ℝ)*(2*Real.pi*t))
    exact (mul_le_mul_of_nonneg_left hcos (norm_nonneg _)).trans (by simp [Real.norm_eq_abs,Complex.abs_re_le_norm])
  have hi (k : ℤ) : Integrable (F k) τ :=
    (integrable_const ‖cutoffTest n (k:ℝ)‖).mono' (by apply Measurable.aestronglyMeasurable; dsimp [F]; fun_prop) (ae_of_all _ (hb k))
  have hsn : Summable (fun k : ℤ => ∫ t, ‖F k t‖ ∂τ) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (f := fun k : ℤ => τ.real univ * ‖cutoffTest n (k:ℝ)‖) _ ((cutoff_samples_summable n).norm.mul_left _)
    intro k
    simpa only [integral_const,smul_eq_mul] using integral_mono (hi k).norm
      (integrable_const (μ := τ) ‖cutoffTest n (k:ℝ)‖) (hb k)
  calc
    _ = ∑' k : ℤ, ∫ t, F k t ∂τ := by simp [F,integral_const_mul]
    _ = ∫ t, ∑' k : ℤ, F k t ∂τ := integral_tsum_of_summable_integral_norm hi hsn
    _ = _ := integral_congr_ae (hsupp.mono (fun t ht => sampled_cosine_cutoff n t ht))

#print axioms sampled_cosine_cutoff
#print axioms integrated_cosine_cutoff
end Work2.Windows
