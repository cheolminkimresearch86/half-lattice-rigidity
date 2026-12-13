module

public import Work2.Bump
public import Work2.Poisson

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! A normalized anchor with arbitrarily narrow Fourier support.
Its Fourier transform equals one at zero, hence its spatial integral is one. -/
noncomputable section
open MeasureTheory Set SchwartzMap
open scoped ContDiff FourierTransform
namespace Work2

def anchorBump (d : ℝ) (hd : 0 < d) : ContDiffBump (0 : ℝ) :=
  ⟨d/2, d, by linarith, by linarith⟩

def anchorSpectrum (d : ℝ) (hd : 0 < d) : SchwartzMap ℝ ℂ :=
  schwartzOfCompactSmooth (fun x => ((anchorBump d hd x : ℝ):ℂ))
    (Complex.ofRealCLM.contDiff.comp (anchorBump d hd).contDiff)
    (by
      apply HasCompactSupport.intro (isCompact_Icc (a := -d) (b := d))
      intro x hx
      suffices h : anchorBump d hd x = 0 by simp [h]
      apply image_eq_zero_of_notMem_tsupport
      rw [(anchorBump d hd).tsupport_eq]
      simpa [anchorBump, Real.closedBall_eq_Icc] using hx)

def narrowAnchor (d : ℝ) (hd : 0 < d) : SchwartzMap ℝ ℂ :=
  (FourierTransform.fourierCLE ℝ (SchwartzMap _ _)).symm (anchorSpectrum d hd)

theorem fourier_narrowAnchor (d : ℝ) (hd : 0 < d) :
    SchwartzMap.fourierTransformCLM ℝ (narrowAnchor d hd) = anchorSpectrum d hd :=
  (FourierTransform.fourierCLE ℝ (SchwartzMap _ _)).apply_symm_apply _

theorem narrowAnchor_support (d : ℝ) (hd : 0 < d) :
    tsupport (SchwartzMap.fourierTransformCLM ℝ (narrowAnchor d hd)) ⊆ Icc (-d) d := by
  rw [fourier_narrowAnchor]
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hb : anchorBump d hd x ≠ 0 := by
    intro hh
    apply hx
    change ((anchorBump d hd x : ℝ):ℂ) = 0
    simp [hh]
  have h := subset_tsupport _ hb
  rw [(anchorBump d hd).tsupport_eq] at h
  simpa [anchorBump, Real.closedBall_eq_Icc] using h

theorem narrowAnchor_integral (d : ℝ) (hd : 0<d) : (∫ t, narrowAnchor d hd t) = 1 := by
  have h := congrArg (fun f : SchwartzMap ℝ ℂ => f 0) (fourier_narrowAnchor d hd)
  have h₀ : anchorSpectrum d hd 0 = 1 := by
    change ((anchorBump d hd 0 : ℝ) : ℂ) = 1
    rw [(anchorBump d hd).one_of_mem_closedBall (Metric.mem_closedBall_self (anchorBump d hd).rIn_pos.le)]
    norm_num
  simpa [h₀, SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe,
    Real.fourier_real_eq_integral_exp_smul] using h

end Work2
