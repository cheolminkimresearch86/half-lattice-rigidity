module

public import Work2.W8QuantWindows
public import Work2.W8Taper
public import Work2.W8ExactCutoffBounds
public import Work2.W8PositiveAutocorrelation

@[expose] public section

/-! The frequency densities of the two normalized physical sinc-power windows.
Squaring the inverse of a real even density corresponds to convolution. -/
open MeasureTheory Set
open scoped FourierTransform Convolution
noncomputable section
namespace Work2.QuantWindows
open Cutoffs

theorem triangle_support : Function.support (W8.overlap 1) ⊆ Icc (-1:ℝ) 1 := by
  intro x hx
  by_contra hh
  have hx' : 1 < |x| := lt_of_not_ge (fun h => hh (abs_le.mp h))
  exact hx (max_eq_right (by linarith : 1-|x|≤0))

theorem triangle_continuous : Continuous (W8.overlap 1) := by unfold W8.overlap; fun_prop
theorem triangle_compact : HasCompactSupport (W8.overlap 1) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal triangle_support isClosed_Icc)

def triangle : Kernel 1 where
  density := W8.overlap 1
  integrable := triangle_continuous.integrable_of_hasCompactSupport triangle_compact
  nonneg := fun x => le_max_right _ _
  even := fun x => by simp [W8.overlap]
  support := triangle_support
  mass := by
    have h := W8.sine_square_inverse_triangle 0
    simp only [modulation,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,integral_complex_ofReal,
      sineKernel_zero,Complex.ofReal_one,one_pow] at h
    exact_mod_cast h

private theorem triangle_inverse (x : ℝ) : inverse triangle.density x=(sineKernel x:ℂ)^2 := by
  rw [inverse_eq_inverseWeight]
  exact W8.sine_square_inverse_triangle x

private theorem square_continuous {γ : ℝ} (K : Kernel γ) (hc : Continuous K.density) :
    Continuous (squareKernel K).density :=
  (show HasCompactSupport K.density from isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal K.support isClosed_Icc)).continuous_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) K.integrable.locallyIntegrable hc

def vKernel := squareKernel (squareKernel (scaleKernel triangle (1/16) (by norm_num)))
def wKernel := squareKernel vKernel

theorem vKernel_continuous : Continuous vKernel.density := by
  apply square_continuous
  apply square_continuous
  exact continuous_const.mul (triangle_continuous.comp (continuous_id.div_const _))

theorem wKernel_continuous : Continuous wKernel.density := square_continuous _ vKernel_continuous

theorem vKernel_inverse (x : ℝ) : inverse vKernel.density x = (numerator x:ℂ) := by
  simp only [vKernel,squareKernel_inverse,inverse_scaleKernel,triangle_inverse,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,←pow_mul,←Complex.ofReal_pow,numerator,show (1/16:ℝ)*x=x/16 by ring]
  norm_num
  rw [←Complex.ofReal_pow,←Complex.ofReal_pow,Even.pow_abs (by decide : Even 8)]

theorem wKernel_inverse (x : ℝ) : inverse wKernel.density x = ((numerator x)^2:ℝ) := by
  rw [wKernel,squareKernel_inverse,vKernel_inverse,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem v_inverse_representation (x : ℝ) :
    (v x:ℂ) = W8.inverseWeight (fun ξ => vKernel.density ξ/normFactor) x := by
  unfold v
  rw [Complex.ofReal_div]
  simp only [W8.inverseWeight,Complex.ofReal_div,div_mul_eq_mul_div,integral_div]
  rw [←vKernel_inverse,inverse_eq_inverseWeight]
  rfl

theorem w_inverse_representation (x : ℝ) :
    (w x:ℂ) = W8.inverseWeight (fun ξ => wKernel.density ξ/normFactor^2) x := by
  unfold w v
  rw [div_pow,Complex.ofReal_div]
  simp only [W8.inverseWeight,Complex.ofReal_div,div_mul_eq_mul_div,integral_div]
  rw [←wKernel_inverse,inverse_eq_inverseWeight]
  rfl

theorem v_fourier (ξ : ℝ) : 𝓕 (fun x : ℝ => (v x:ℂ)) ξ = (vKernel.density ξ/normFactor:ℝ) := by
  rw [W8.fourier_wave]
  have he : (fun x => (v x:ℂ)) = W8.inverseWeight (fun ξ => vKernel.density ξ/normFactor) := funext v_inverse_representation
  simp_rw [v_inverse_representation]
  exact W8.inverseWeight_forward (vKernel_continuous.div_const _) (vKernel.integrable.div_const _) (he ▸ v_integrable.ofReal) ξ

theorem w_fourier (ξ : ℝ) : 𝓕 (fun x : ℝ => (w x:ℂ)) ξ = (wKernel.density ξ/normFactor^2:ℝ) := by
  rw [W8.fourier_wave]
  have he : (fun x => (w x:ℂ)) = W8.inverseWeight (fun ξ => wKernel.density ξ/normFactor^2) := funext w_inverse_representation
  simp_rw [w_inverse_representation]
  exact W8.inverseWeight_forward (wKernel_continuous.div_const _) (wKernel.integrable.div_const _) (he ▸ w_integrable.ofReal) ξ

theorem v_fourier_band : tsupport (𝓕 (fun x => (v x:ℂ))) ⊆ Icc (-(1/4):ℝ) (1/4) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have h : vKernel.density x ≠ 0 := fun hz => hx (by rw [v_fourier,hz,zero_div,Complex.ofReal_zero])
  convert! vKernel.support h using 1 <;> norm_num

theorem w_fourier_band : tsupport (𝓕 (fun x => (w x:ℂ))) ⊆ Icc (-(1/2):ℝ) (1/2) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have h : wKernel.density x ≠ 0 := fun hz => hx (by rw [w_fourier,hz,zero_div,Complex.ofReal_zero])
  convert! wKernel.support h using 1 <;> norm_num

#print axioms v_fourier_band
#print axioms w_fourier_band
end Work2.QuantWindows
