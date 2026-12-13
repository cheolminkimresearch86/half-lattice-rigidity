module

public import Work2.Poisson

@[expose] public section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set SchwartzMap
open scoped FourierTransform

noncomputable section
namespace Work2

def dilateSchwartz (f : SchwartzMap ℝ ℂ) (ε : ℝ) (hε : 0 < ε) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 ε hε.ne')) f

@[simp] theorem dilateSchwartz_apply (f : SchwartzMap ℝ ℂ) (ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    dilateSchwartz f ε hε x = f (ε*x) := by simp [dilateSchwartz, mul_comm]

theorem fourier_dilateSchwartz (f : SchwartzMap ℝ ℂ) (ε : ℝ) (hε : 0 < ε) (u : ℝ) :
    fourierTransformCLM ℝ (dilateSchwartz f ε hε) u =
    (ε⁻¹ : ℝ) • fourierTransformCLM ℝ f (u/ε) := by
  simp only [fourierTransformCLM_apply, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
    dilateSchwartz_apply, smul_eq_mul]
  let g := fun t : ℝ => Complex.exp (((-2 * Real.pi * t * (u/ε) : ℝ):ℂ)*Complex.I) * f t
  have he (t : ℝ) : Complex.exp (((-2 * Real.pi * t * u : ℝ):ℂ)*Complex.I) * f (ε*t) =
      g (ε*t) := by
    dsimp only [g]
    congr 2
    have h : -2*Real.pi*(ε*t)*(u/ε) = -2*Real.pi*t*u := by field_simp <;> ring
    rw [h]
  simp_rw [he]
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hε)]

theorem dilateSchwartz_support (f : SchwartzMap ℝ ℂ) (ε : ℝ) (hε : 0 < ε)
    (hf : tsupport (fourierTransformCLM ℝ f) ⊆ Icc (-1) 1) :
    tsupport (fourierTransformCLM ℝ (dilateSchwartz f ε hε)) ⊆ Icc (-ε) ε := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  by_contra hn
  have hm : u/ε ∉ tsupport (fourierTransformCLM ℝ f) := by
    intro h
    obtain ⟨hl,hr⟩ := hf h
    apply hn
    constructor
    · have := (le_div_iff₀ hε).mp hl
      linarith
    · have := (div_le_iff₀ hε).mp hr
      linarith
  exact hu (by rw [fourier_dilateSchwartz, image_eq_zero_of_notMem_tsupport hm, smul_zero])

#print axioms Work2.dilateSchwartz_apply
#print axioms Work2.fourier_dilateSchwartz
#print axioms Work2.dilateSchwartz_support

end Work2
