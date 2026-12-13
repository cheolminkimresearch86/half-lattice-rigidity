module

public import Work2.W8WindowBand
public import Work2.W8PositiveWeights

@[expose] public section

/-! The normalized nonnegative autocorrelation spectrum gives the required
translation modulus directly on the Fourier interval of radius one quarter. -/
open MeasureTheory Set
open scoped FourierTransform ContDiff
noncomputable section
namespace Work2.QuantWindows
open Cutoffs

def vSpectrum (ξ : ℝ) := ‖𝓕 (fun x => (v x:ℂ)) ξ‖^2

theorem vSpectrum_support : Function.support vSpectrum ⊆ Icc (-(1/4):ℝ) (1/4) := by
  intro x hx
  apply v_fourier_band
  apply subset_tsupport
  intro h
  exact hx (by simp [vSpectrum,h])

theorem vSpectrum_integrable : Integrable vSpectrum := by
  have hc : Continuous vSpectrum := (W8.continuous_fourier_wave v_integrable.ofReal).norm.pow 2
  exact hc.integrable_of_hasCompactSupport (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal vSpectrum_support isClosed_Icc))

theorem vCorrelation_inverse (s : ℝ) :
    inverse vSpectrum s = ((∫ r : ℝ, v r*v (r+s) : ℝ):ℂ) := by
  rw [inverse_eq_inverseWeight]
  have hK : HasCompactSupport (𝓕 (fun x => (v x:ℂ))) := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) v_fourier_band
  have h := W8.fourier_autocorrelation (Complex.continuous_ofReal.comp v_continuous) v_integrable.ofReal
    (W8.continuous_transform_integrable_of_compact v_integrable.ofReal hK) s
  simpa only [vSpectrum,W8.autocorrelation,Function.comp_apply,Complex.conj_ofReal,←Complex.ofReal_mul,integral_complex_ofReal] using! h

def vSpectrumKernel : Kernel (1/4) where
  density := vSpectrum
  nonneg := fun x => sq_nonneg _
  support := vSpectrum_support
  integrable := vSpectrum_integrable
  even := fun x => by simp only [vSpectrum,v_fourier,vKernel.even]
  mass := by
    have h := vCorrelation_inverse 0
    rw [inverse_zero,integral_complex_ofReal] at h
    simp only [add_zero,←sq,show (fun r => v r^2) = w from rfl,integral_w] at h
    exact_mod_cast h

theorem v_correlation_bounds (s : ℝ) :
    (0≤∫ r : ℝ, v r*v (r+s)) ∧ (∫ r : ℝ, v r*v (r+s))≤1 ∧
      |1-∫ r : ℝ, v r*v (r+s)| ≤ 2*|s| := by
  have h := norm_inverse_kernel_le_one vSpectrumKernel s
  have he := kernel_error vSpectrumKernel (by norm_num) s
  change ‖inverse vSpectrum s‖ ≤ 1 at h
  change ‖inverse vSpectrum s-1‖ ≤ _ at he
  rw [vCorrelation_inverse,Complex.norm_real,Real.norm_eq_abs] at h
  rw [vCorrelation_inverse,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at he
  refine ⟨integral_nonneg (fun x => mul_nonneg (v_nonneg x) (v_nonneg _)),(le_abs_self _).trans h,he.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg s)

#print axioms v_correlation_bounds
end Work2.QuantWindows
