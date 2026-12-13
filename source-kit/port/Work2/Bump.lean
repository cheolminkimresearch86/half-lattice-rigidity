module

public import Work2.SmoothSchwartz
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic

@[expose] public section

/-! A real and even bandlimited Schwartz cutoff, constructed by Fourier inversion
of a nonnegative normalized smooth bump. -/
noncomputable section
open MeasureTheory Set SchwartzMap
open scoped FourierTransform ContDiff ComplexConjugate
namespace Work2

def unitFrequencyBump : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩

def frequencyBump : SchwartzMap ℝ ℂ :=
  schwartzOfCompactSmooth (fun x => ((unitFrequencyBump.normed volume x : ℝ):ℂ))
    (Complex.ofRealCLM.contDiff.comp (unitFrequencyBump.contDiff_normed))
    (by
      apply HasCompactSupport.intro (isCompact_Icc (α := ℝ))
      intro x hx
      suffices h : unitFrequencyBump.normed volume x = 0 by simp [h]
      apply image_eq_zero_of_notMem_tsupport
      rw [unitFrequencyBump.tsupport_normed_eq]
      simpa [unitFrequencyBump, Real.closedBall_eq_Icc] using hx)

@[simp] theorem frequencyBump_apply (x : ℝ) :
    frequencyBump x = (unitFrequencyBump.normed volume x : ℝ) := rfl

def bandCutoff : SchwartzMap ℝ ℂ := (FourierTransform.fourierCLE ℝ (SchwartzMap _ _)).symm frequencyBump

theorem fourier_bandCutoff : SchwartzMap.fourierTransformCLM ℝ bandCutoff = frequencyBump :=
  (FourierTransform.fourierCLE ℝ (SchwartzMap _ _)).apply_symm_apply _

theorem bandCutoff_support : tsupport (SchwartzMap.fourierTransformCLM ℝ bandCutoff) ⊆ Icc (-1) 1 := by
  rw [fourier_bandCutoff]
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  have hx' : x ∈ Function.support (unitFrequencyBump.normed volume) := by
    intro hz
    exact hx (by simp [hz])
  have := subset_tsupport _ hx'
  rw [unitFrequencyBump.tsupport_normed_eq] at this
  simpa [unitFrequencyBump, Real.closedBall_eq_Icc] using this

theorem bandCutoff_integral (x : ℝ) :
    bandCutoff x = ∫ v : ℝ, Complex.exp (((2*Real.pi*v*x : ℝ):ℂ)*Complex.I) *
      (unitFrequencyBump.normed volume v : ℝ) := by
  change 𝓕 (frequencyBump : ℝ → ℂ) (-x) = _
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  apply ae_of_all
  intro v
  simp only [smul_eq_mul, frequencyBump_apply]
  congr 3
  ring

@[simp] theorem bandCutoff_zero : bandCutoff 0 = 1 := by
  simp [bandCutoff_integral, integral_complex_ofReal, unitFrequencyBump.integral_normed]

theorem bandCutoff_norm_le_one (x : ℝ) : ‖bandCutoff x‖ ≤ 1 := by
  rw [bandCutoff_integral]
  apply (norm_integral_le_integral_norm _).trans
  simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (unitFrequencyBump.nonneg_normed _), one_mul,
    unitFrequencyBump.integral_normed] using (le_rfl : (1:ℝ) ≤ 1)

theorem bandCutoff_even (x : ℝ) : bandCutoff (-x) = bandCutoff x := by
  rw [bandCutoff_integral, bandCutoff_integral]
  conv_lhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  apply ae_of_all
  intro v
  simp [ContDiffBump.normed_neg]

theorem bandCutoff_real (x : ℝ) : conj (bandCutoff x) = bandCutoff x := by
  rw [← bandCutoff_even x]
  conv_rhs => rw [bandCutoff_even, bandCutoff_integral]
  rw [bandCutoff_integral, ← integral_conj]
  apply integral_congr_ae
  apply ae_of_all
  intro v
  have htwo : conj (2 : ℂ) = 2 := by simpa only [← one_add_one_eq_two, map_add, map_one]
  simp [← Complex.exp_conj, htwo]

end Work2
