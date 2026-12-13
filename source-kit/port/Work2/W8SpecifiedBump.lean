module

public import Work2.W8Taper

@[expose] public section

/-! The positive central profile and the integral-one physical anchor both come from
the explicitly specified manuscript bump. -/
noncomputable section
open MeasureTheory Set SchwartzMap
open scoped FourierTransform ContDiff
namespace Work2.Cutoffs

def paperKernel (d : ℝ) (hd : 0<d) : Kernel d :=
  let K := scaleKernel baseKernel (2*d) (by positivity : 0<2*d)
  have hs : Function.support K.density ⊆ Icc (-d) d := fun x hx =>
    ⟨by linarith [(K.support hx).1],by linarith [(K.support hx).2]⟩
  { K with support := hs }

theorem paperKernel_density {d : ℝ} (hd : 0<d) (x : ℝ) :
    (paperKernel d hd).density x = (2*d)⁻¹ * (explicitBump (x/(2*d))/∫u, explicitBump u) := rfl

theorem paperKernel_smooth {d : ℝ} (hd : 0<d) : ContDiff ℝ ∞ (paperKernel d hd).density := by
  rw [show (paperKernel d hd).density = _ from funext (paperKernel_density hd)]
  exact contDiff_const.mul ((explicitBump_smooth.comp (contDiff_id.div_const _)).div_const _)

theorem paperKernel_zero_pos {d : ℝ} (hd : 0<d) : 0 < (paperKernel d hd).density 0 := by
  rw [paperKernel_density hd]
  simp only [zero_div,explicitBump,zero_pow (by decide : 2≠0),mul_zero,sub_zero]
  exact mul_pos (inv_pos.mpr (by positivity)) (div_pos (expNegInvGlue.pos_of_pos zero_lt_one) explicitBump_mass_pos)

def paperAnchor (d : ℝ) (hd : 0<d) : SchwartzMap ℝ ℂ :=
  (((paperKernel d hd).density 0)⁻¹:ℂ) • kernelTest (paperKernel d hd) (paperKernel_smooth hd)

theorem paperAnchor_band {d : ℝ} (hd : 0<d) : tsupport (𝓕 ((paperAnchor d hd) : ℝ → ℂ)) ⊆ Icc (-d) d := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  apply (paperKernel d hd).support
  intro he
  apply hx
  change fourierTransformCLM ℂ (paperAnchor d hd) x = 0
  rw [paperAnchor,map_smul,SchwartzMap.smul_apply]
  change _ • (𝓕 (kernelTest _ _) x) = _
  rw [kernelTest_fourier,he,Complex.ofReal_zero,smul_zero]

theorem paperAnchor_integral {d : ℝ} (hd : 0<d) : (∫ x, paperAnchor d hd x) = 1 := by
  let K := paperKernel d hd
  have h := kernelTest_fourier K (paperKernel_smooth hd) 0
  have H : (∫ x, kernelTest K (paperKernel_smooth hd) x) = (K.density 0:ℂ) := by
    simpa only [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,
      mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul] using h
  change (∫ x, ((K.density 0)⁻¹:ℂ) • kernelTest K (paperKernel_smooth hd) x)=_
  rw [integral_smul,H,smul_eq_mul,inv_mul_cancel₀ (by exact_mod_cast (paperKernel_zero_pos hd).ne')]

#print axioms paperKernel_density
#print axioms paperAnchor_integral
end Work2.Cutoffs
