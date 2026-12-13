module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Work2.PairProduct
public import Work2.StrictRegion
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Tactic

@[expose] public section
set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set SchwartzMap
open scoped FourierTransform
namespace Work2.Model

def pairChart : ℝ × ℝ ≃ᵐ Coordinates 2 :=
  (MeasurableEquiv.shearAddRight ℝ).trans MeasurableEquiv.finTwoArrow.symm

@[simp] theorem pairChart_zero (z : ℝ × ℝ) : pairChart z 0 = z.1 := rfl
@[simp] theorem pairChart_one (z : ℝ × ℝ) : pairChart z 1 = z.1 + z.2 := rfl

theorem pairChart_preserving : MeasurePreserving pairChart volume volume :=
  ((volume_preserving_finTwoArrow ℝ).symm _).comp (measurePreserving_prod_add volume volume)

theorem fourier_anchoredPair (w f : SchwartzMap ℝ ℂ) (ξ : Coordinates 2) :
    fourier (anchoredPair w f) ξ =
      SchwartzMap.fourierTransformCLM ℝ w (ξ 0 + ξ 1) *
        SchwartzMap.fourierTransformCLM ℝ f (ξ 1) := by
  unfold fourier
  rw [← pairChart_preserving.integral_comp pairChart.measurableEmbedding]
  simp only [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
    smul_eq_mul]
  rw [← integral_prod_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  simp only [Function.comp_apply, anchoredPair_apply, pairChart_zero, pairChart_one,
    add_sub_cancel_left, Fin.sum_univ_two]
  have h : ((-2 * Real.pi * (z.1 * ξ 0 + (z.1+z.2)*ξ 1) : ℝ):ℂ) * Complex.I =
      ((-2*Real.pi*z.1*(ξ 0+ξ 1) : ℝ):ℂ)*Complex.I +
      ((-2*Real.pi*z.2*ξ 1 : ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [h, Complex.exp_add]
  ring

/-- A closed compact frequency rectangle in the anchor/displacement coordinates
is strictly inside the paper's open region whenever d+2b<2. -/
theorem strict_anchoredPair (w f : SchwartzMap ℝ ℂ) {d b : ℝ}
    (hw : tsupport (SchwartzMap.fourierTransformCLM ℝ w) ⊆ Icc (-d) d)
    (hf : tsupport (SchwartzMap.fourierTransformCLM ℝ f) ⊆ Icc (-b) b)
    (hb : d+2*b<2) : StrictTest (anchoredPair w f) := by
  let K := {ξ : Coordinates 2 | |ξ 0+ξ 1| ≤ d ∧ |ξ 1| ≤ b}
  have hA : Continuous (fun ξ : Coordinates 2 => |ξ 0 + ξ 1|) := by fun_prop
  have hB : Continuous (fun ξ : Coordinates 2 => |ξ 1|) := by fun_prop
  have hK : IsClosed K := (isClosed_le hA (continuous_const (y := d))).inter
    (isClosed_le hB (continuous_const (y := b)))
  have hsub : tsupport (fourier (anchoredPair w f)) ⊆ K := by
    apply closure_minimal _ hK
    intro ξ hξ
    change fourier (anchoredPair w f) ξ ≠ 0 at hξ
    rw [fourier_anchoredPair] at hξ
    exact ⟨abs_le.2 (hw (subset_tsupport _ (left_ne_zero_of_mul hξ))),
      abs_le.2 (hf (subset_tsupport _ (right_ne_zero_of_mul hξ)))⟩
  have bound {ξ : Coordinates 2} (h : ξ ∈ K) : bandwidth ξ ≤ d+2*b := by
    have h₁ := abs_sub (ξ 0+ξ 1) (ξ 1)
    simp only [add_sub_cancel_right] at h₁
    simp only [bandwidth, Fin.sum_univ_two]
    linarith [h.1,h.2]
  have hkbox : tsupport (fourier (anchoredPair w f)) ⊆
      Set.pi univ (fun _ : Fin 2 => Icc (-(d+2*b)) (d+2*b)) := by
    intro ξ hξ i _
    apply abs_le.1
    refine le_trans ?_ (bound (hsub hξ))
    exact Finset.single_le_sum (fun j _ => abs_nonneg (ξ j)) (Finset.mem_univ i)
  refine ⟨(isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_tsupport _) hkbox,
    fun ξ hξ => lt_of_le_of_lt (bound (hsub hξ)) hb⟩

theorem reference_anchoredPair (w f : SchwartzMap ℝ ℂ) :
    (∫ x : Coordinates 2, anchoredPair w f x * (sineDensity x : ℂ)) =
      (∫ t, w t) * ∫ u, f u * ((1 - Work2.sineKernel u ^ 2 : ℝ):ℂ) := by
  rw [← pairChart_preserving.integral_comp pairChart.measurableEmbedding, ← integral_prod_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change anchoredPair w f (pairChart z) * (sineDensity (pairChart z) : ℂ) = _
  unfold sineDensity
  rw [Matrix.det_fin_two]
  simp only [anchoredPair_apply, pairChart_zero, pairChart_one,
    add_sub_cancel_left, sub_self, Work2.sineKernel_zero, mul_one]
  simp only [show z.1 - (z.1+z.2) = -z.2 by ring, add_sub_cancel_left,
    Work2.sineKernel_neg, sq, mul_assoc]

end Work2.Model
