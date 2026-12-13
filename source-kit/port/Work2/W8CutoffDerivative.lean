module

public import Work2.W8CutoffFourier
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! First-derivative and snapping estimates for the edge test, with the printed
constants and without a smoothness assumption on its kernel. -/
open MeasureTheory Set Filter
open scoped FourierTransform
namespace Work2.Cutoffs

private theorem inverse_even_eq_fourier {f : ℝ → ℝ} (he : ∀ x, f (-x)=f x) :
    inverse f = 𝓕 (fun x => (f x:ℂ)) := by
  funext x
  rw [inverse_eq_fourierInv,Real.fourierInv_eq_fourier_comp_neg]
  simp only [he]

private theorem edge_moment {γ : ℝ} (K : Kernel γ) (hγ : 0 ≤ γ) :
    Integrable (fun ξ : ℝ => ξ • (edge K ξ:ℂ)) := by
  have hi : Integrable (edge K) := window_integrable K _
  apply (hi.const_mul (1/2+γ)).mono'
  · exact measurable_id.aestronglyMeasurable.smul hi.ofReal.aestronglyMeasurable
  apply ae_of_all
  intro t
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ edge K t from window_nonneg K _ t)]
  by_cases h : edge K t = 0
  · simp [h]
  have ht := window_support K (1/2) (subset_tsupport _ h)
  apply mul_le_mul_of_nonneg_right _ (window_nonneg K _ t)
  exact abs_le.mpr ⟨by linarith [ht.1],ht.2⟩

theorem edge_differentiable {γ : ℝ} (K : Kernel γ) (hγ : 0 ≤ γ) :
    Differentiable ℝ (inverse (edge K)) := by
  rw [inverse_even_eq_fourier (f := edge K) (window_even K (1/2))]
  intro x
  exact (Real.hasDerivAt_fourier (window_integrable K (1/2)).ofReal (edge_moment K hγ) x).differentiableAt

theorem edge_derivative_bound {γ : ℝ} (K : Kernel γ) (hγ : 0 ≤ γ) (x : ℝ) :
    ‖deriv (inverse (edge K)) x‖ ≤ 2*Real.pi*(1/2+γ) := by
  have hi : Integrable (edge K) := window_integrable K _
  rw [inverse_even_eq_fourier (f := edge K) (window_even K (1/2)),Real.deriv_fourier hi.ofReal (edge_moment K hγ)]
  apply (Real.norm_fourier_le_integral_norm _ _).trans
  let C := 2*Real.pi*(1/2+γ)
  have h (t : ℝ) : ‖(-2*(Real.pi:ℂ)*Complex.I*t) • (edge K t:ℂ)‖ ≤ C*edge K t := by
    by_cases ht : edge K t = 0
    · simp [ht]
    obtain ⟨hl,hr⟩ := window_support K (1/2) (subset_tsupport _ ht)
    have ha : |t| ≤ 1/2+γ := abs_le.mpr ⟨by linarith,hr⟩
    simp only [norm_smul,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le,abs_of_nonneg (show 0 ≤ edge K t from window_nonneg K _ t),C]
    gcongr
    exact window_nonneg K _ t
  have hG : Integrable (fun t : ℝ => ‖(-2*(Real.pi:ℂ)*Complex.I*t) • (edge K t:ℂ)‖) := by
    apply (hi.const_mul C).mono'
    · apply AEStronglyMeasurable.norm
      exact (by fun_prop : Continuous (fun t : ℝ => -2*(Real.pi:ℂ)*Complex.I*t)).aestronglyMeasurable.smul hi.ofReal.aestronglyMeasurable
    · exact ae_of_all _ fun t => by simpa [Real.norm_of_nonneg (norm_nonneg _)] using h t
  have hI := integral_mono hG (hi.const_mul C) h
  have hM : (∫ t, edge K t) = 1 := by rw [edge,window_integral K _ (by norm_num)]; norm_num
  rw [integral_const_mul,hM,mul_one] at hI
  exact hI

theorem edge_derivative_lt_four {γ : ℝ} (K : Kernel γ) (hγ : 0 ≤ γ) (hu : γ < 1/8) (x : ℝ) :
    ‖deriv (inverse (edge K)) x‖ < 4 := by
  apply (edge_derivative_bound K hγ x).trans_lt
  have h := mul_lt_mul_of_pos_left (show 1/2+γ < 5/8 by linarith)
    (by positivity : 0 < 2*Real.pi)
  nlinarith only [h,Real.pi_lt_d2]

theorem edge_snapping {γ : ℝ} (K : Kernel γ) (hγ : 0 ≤ γ) (hu : γ < 1/8) (x y : ℝ) :
    ‖inverse (edge K) x-inverse (edge K) y‖ ≤ 4*|x-y| := by
  exact (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => edge_differentiable K hγ t) (fun t _ => (edge_derivative_lt_four K hγ hu t).le)
    (mem_univ y) (mem_univ x)

#print axioms edge_differentiable
#print axioms edge_derivative_bound
#print axioms edge_snapping
end Work2.Cutoffs
