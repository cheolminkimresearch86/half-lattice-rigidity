module

public import Work2.BandSynthesis
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Smoothness with uniformly bounded derivatives for a compact frequency measure. -/

open MeasureTheory
open scoped Topology FourierTransform ContDiff
namespace Work2

private noncomputable def negativeDot (n : ℕ) :
    Model.Coordinates n →L[ℝ] Model.Coordinates n →L[ℝ] ℝ :=
  -(∑ i : Fin n, (ContinuousLinearMap.proj i : Model.Coordinates n →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj i : Model.Coordinates n →L[ℝ] ℝ))

private theorem negativeDot_apply {n : ℕ} (u x : Model.Coordinates n) :
    negativeDot n u x = -(∑ i, x i * u i) := by
  simp [negativeDot, Finset.sum_apply, ContinuousLinearMap.sum_apply, mul_comm]

theorem temperate_characteristic {n : ℕ} (ν : Measure (Model.Coordinates n))
    [IsFiniteMeasure ν] {R : ℝ} (hR : ∀ᵐ u ∂ν, ‖u‖ ≤ R) :
    Function.HasTemperateGrowth (fun x => ∫ u, coordinateWave u x ∂ν) := by
  let L := negativeDot n
  let f := fun _ : Model.Coordinates n => (1:ℂ)
  have hrep : (fun x => ∫ u, coordinateWave u x ∂ν) =
      VectorFourier.fourierIntegral 𝐞 ν L.toLinearMap₁₂ f := by
    funext x
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    simp [coordinateWave, f, L, Circle.smul_def, Real.fourierChar_apply, negativeDot_apply,
      ContinuousLinearMap.toLinearMap₁₂_apply, Complex.exp_mul_I, mul_assoc]
  rw [hrep]
  have hmoment (k : ℕ) : Integrable (fun u => ‖u‖ ^ k * ‖f u‖) ν := by
    apply (integrable_const (μ := ν) (R^k)).mono'
    · apply Measurable.aestronglyMeasurable
      dsimp [f]; fun_prop
    · filter_upwards [hR] with u hu
      simp [f]
      gcongr
  have hfm : AEStronglyMeasurable f ν := aestronglyMeasurable_const
  constructor
  · exact VectorFourier.contDiff_fourierIntegral L (fun i _ => hmoment i)
  · intro k
    let p := fun v => VectorFourier.fourierPowSMulRight L f v k
    refine ⟨0, (∫ v, ‖p v‖ ∂ν), fun x => ?_⟩
    rw [VectorFourier.iteratedFDeriv_fourierIntegral (N := (⊤ : ℕ∞)) L
      (fun i _ => hmoment i) hfm (le_top : (k : ℕ∞) ≤ ⊤), pow_zero, mul_one]
    exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ p x

#print axioms Work2.temperate_characteristic

end Work2
