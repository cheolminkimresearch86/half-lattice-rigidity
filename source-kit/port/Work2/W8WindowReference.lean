module

public import Work2.W8SpectralSpread
public import Work2.W8RefMeanGap

@[expose] public section

/-! Reference center and ordinary edge-minus-inner estimate for conditions six
and seven of the finite certificate.  The sine expectations are the actual
two-dimensional determinant integrals. -/
open MeasureTheory Set
open scoped FourierTransform Convolution ComplexConjugate
noncomputable section
namespace Work2.QuantWindows
open Cutoffs

private theorem inverse_window_re {γ : ℝ} (K : Kernel γ) {r : ℝ} (hr : 0<r) (x : ℝ) :
    ((inverse (window K r) x).re : ℂ) = inverse (window K r) x := by
  apply Complex.conj_eq_iff_re.1
  rw [inverse_window,inverse_box hr,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
  exact congrArg _ (kernel_inverse_real K x)

theorem edgePolynomial_continuous {γ : ℝ} (hp : 0<γ) : Continuous (edgePolynomial γ hp) := by
  unfold edgePolynomial
  rw [inverse_eq_inverseWeight]
  exact Complex.continuous_re.comp (W8.continuous_inverseWeight (window_integrable _ _))

theorem edgePolynomial_integrable {γ : ℝ} (hp : 0<γ) (hu : γ<1/8) : Integrable (edgePolynomial γ hp) :=
  (envelope_integrable hp (by linarith)).mono' (edgePolynomial_continuous hp).aestronglyMeasurable
    (ae_of_all _ (fun x => (Complex.abs_re_le_norm _).trans (edge_inner_envelopes hp hu x).1))

private theorem physical_spectral_mean {L : ℝ} (hL : 0<L) {g f : ℝ→ℝ} (hg : Integrable g) (hf : Measurable f)
    (hfi : Integrable f) (he : ∀ x, inverse g x = (f x:ℂ)) :
    W8.refMean v f L + f 0 = W8.sinePairing (g ⋆ (spreadKernel L hL).density) := by
  let R (u : ℝ) := ∫ r, v r*v (r+u/L)
  have h₀ : R 0=1 := by
    change (∫ r, v r*v (r+0/L))=1
    simpa [w,sq] using! integral_w
  have h (u : ℝ) : W8.inverseWeight (g ⋆ (spreadKernel L hL).density) u = ((f u*R u:ℝ):ℂ) := by
    rw [←inverse_eq_inverseWeight,inverse_convolution hg (spreadKernel L hL).integrable,spread_inverse,he,Complex.ofReal_mul]
  have hi (u : ℝ) : (((f u*R u:ℝ):ℂ)*(1-(sineKernel u:ℂ)^2)) =
      ((f u*(1-sineKernel u^2)*R u:ℝ):ℂ) := by push_cast;ring
  rw [W8.refMean_gap_integral hf hfi hL,W8.sinePairing]
  simp only [h,hi,integral_complex_ofReal,Complex.add_re,Complex.ofReal_re,h₀,mul_one]
  ring

theorem inner_reference_mean {t L : ℝ} (ht : 0<t) (hu : t≤1/16) (hL₁ : 1≤L) :
    0 ≤ W8.refMean v (innerPolynomial t ht) L ∧
      W8.refMean v (innerPolynomial t ht) L ≤ 1/4+4*t+1/(4*L) := by
  let K := polynomialKernel t ht
  let f := innerPolynomial t ht
  let g := Cutoffs.inner K
  have hL := lt_of_lt_of_le zero_lt_one hL₁
  let S := spreadKernel L hL
  let a := L⁻¹*(1/4:ℝ)
  have ha : 0≤a := by dsimp [a];positivity
  have ha' : a≤1/4 := by dsimp [a]; exact mul_le_of_le_one_left (by norm_num) ((inv_le_one₀ hL).2 hL₁)
  have hag : a=1/(4*L) := by dsimp [a];ring
  have hg : Integrable g := window_integrable K _
  have hgn : ∀ x, 0≤g x := window_nonneg K _
  have hf := innerPolynomial_integrable ht (by linarith : t<1/8)
  have he (x : ℝ) : inverse g x = (f x:ℂ) := (inverse_window_re K (by linarith : 0<1/2-2*t) x).symm
  have hfi : Integrable (inverse g) := (funext he).symm ▸ hf.ofReal
  have hM := physical_spectral_mean hL hg (innerPolynomial_continuous ht).measurable hf he
  have hP := smoothFrequencyPair S (spread_continuous L hL) g hg hgn hfi
  have h₀ : (g ⋆ S.density) 0=1 := smoothed_plateau S g (fun x hx => window_plateau K _ _ (by change |x|≤a at hx;change |x|≤1/2-2*t-t;linarith))
  have hA : (∫ x, g x)=1-4*t := by change (∫ x, window K (1/2-2*t) x)=_;rw [window_integral _ _ (by linarith)];ring
  have hf₀ : f 0 = 1-4*t := by have h := he 0;rw [inverse_zero,integral_complex_ofReal,hA] at h;exact_mod_cast h.symm
  have hmin : 0 ≤ ∫ x, (g ⋆ S.density) x * min |x| 1 := integral_nonneg (fun x => mul_nonneg (spread_nonneg S hgn x) (le_min (abs_nonneg _) zero_le_one))
  have hI := weighted_inner K ht.le a
  have hmax := (spread_moment_bound S (spread_continuous L hL) hg hgn hI.1).trans hI.2
  change (∫ x, (g ⋆ S.density) x * min |x| 1) ≤ 1/4+a*∫ x,g x at hmax
  rw [hA] at hmax
  rw [h₀] at hP
  change W8.refMean v f L + f 0 = W8.sinePairing (g ⋆ S.density) at hM
  rw [hP,hf₀] at hM
  change 0≤W8.refMean v f L ∧ W8.refMean v f L≤1/4+4*t+1/(4*L)
  rw [←hag]
  constructor <;> nlinarith [mul_nonneg ha ht.le]

theorem difference_reference_mean {t L : ℝ} (ht : 0<t) (hu : t≤1/16) (hL₁ : 1≤L) :
    let f := fun u => edgePolynomial t ht u - innerPolynomial t ht u
    W8.refMean v f L + f 0 ≤ 4*t := by
  let K := polynomialKernel t ht
  let f := fun u => edgePolynomial t ht u - innerPolynomial t ht u
  let g := difference K
  have hL := lt_of_lt_of_le zero_lt_one hL₁
  let S := spreadKernel L hL
  have ha : L⁻¹*(1/4:ℝ)≤1/4 := mul_le_of_le_one_left (by norm_num) ((inv_le_one₀ hL).2 hL₁)
  have hg : Integrable g := difference_integrable K
  have hn := difference_nonneg K ht.le
  have hfi : Integrable f := (edgePolynomial_integrable ht (by linarith)).sub (innerPolynomial_integrable ht (by linarith))
  have he (x : ℝ) : inverse g x = (f x:ℂ) := by
    change inverse (fun y => edge K y - Cutoffs.inner K y) x = _
    rw [inverse_eq_inverseWeight,W8.inverseWeight_sub (b:=Cutoffs.inner K) (c:=edge K) (window_integrable K _) (window_integrable K _),
      ←inverse_eq_inverseWeight,←inverse_eq_inverseWeight]
    change _ = (((inverse (window K (1/2)) x).re-(inverse (window K (1/2-2*t)) x).re:ℝ):ℂ)
    rw [Complex.ofReal_sub,inverse_window_re K (by norm_num : (0:ℝ)<1/2),inverse_window_re K (by linarith : 0<1/2-2*t)]
    rfl
  have hM := physical_spectral_mean (f := f) hL hg ((edgePolynomial_continuous ht).sub (innerPolynomial_continuous ht)).measurable hfi he
  have hP := smoothFrequencyPair S (spread_continuous L hL) g hg hn ((funext he).symm ▸ hfi.ofReal)
  have h₀ : (g ⋆ S.density) 0=0 := smoothed_plateau S g (fun x hx => difference_zero_near K ht.le (by linarith))
  change W8.refMean v f L+f 0 ≤ 4*t
  rw [hM,hP,h₀,zero_add,←difference_integral K (by linarith)]
  exact spread_mass_bound S hg hn

#print axioms inner_reference_mean
#print axioms difference_reference_mean
end Work2.QuantWindows
