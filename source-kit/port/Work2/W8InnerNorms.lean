module

public import Work2.W8EnvelopeIntegral
public import Work2.W8ExactCutoffBounds
public import Work2.W8PositiveAutocorrelation
public import Work2.W8RobustSincIntegral

@[expose] public section

/-! The two norms of the actual polynomial inner cutoff used in the variance bound. -/
open MeasureTheory Set
namespace Work2.Cutoffs

noncomputable def innerPolynomial (γ : ℝ) (hp : 0<γ) (x : ℝ) := (inverse (inner (polynomialKernel γ hp)) x).re

theorem innerPolynomial_continuous {γ : ℝ} (hp : 0<γ) : Continuous (innerPolynomial γ hp) := by
  unfold innerPolynomial
  rw [inverse_eq_inverseWeight]
  exact Complex.continuous_re.comp (W8.continuous_inverseWeight (window_integrable _ _))

theorem innerPolynomial_even {γ : ℝ} (hp : 0<γ) (x : ℝ) : innerPolynomial γ hp (-x) = innerPolynomial γ hp x := by
  simp only [innerPolynomial,inverse_eq_inverseWeight,W8.inverseWeight_neg,Complex.conj_re]

theorem innerPolynomial_envelope {γ : ℝ} (hp : 0<γ) (hu : γ<1/8) (x : ℝ) :
    |innerPolynomial γ hp x| ≤ envelope γ x :=
  (Complex.abs_re_le_norm _).trans (edge_inner_envelopes hp hu x).2

theorem innerPolynomial_integrable {γ : ℝ} (hp : 0<γ) (hu : γ<1/8) : Integrable (innerPolynomial γ hp) :=
  (envelope_integrable hp (by linarith)).mono' (innerPolynomial_continuous hp).aestronglyMeasurable
    (ae_of_all _ (innerPolynomial_envelope hp hu))

theorem innerPolynomial_L1 {γ : ℝ} (hp : 0<γ) (hu : γ<1/8) :
    (∫ x, |innerPolynomial γ hp x|) ≤ 3+2*Real.log (1/γ) := by
  rw [←envelope_integral hp (by linarith)]
  exact integral_mono (innerPolynomial_integrable hp hu).abs (envelope_integrable hp (by linarith)) (innerPolynomial_envelope hp hu)

private theorem innerPolynomial_sine {γ : ℝ} (hp : 0<γ) (hu : γ<1/8) (x : ℝ) :
    |innerPolynomial γ hp x| ≤ (2*(1/2-2*γ))*|sineKernel (2*(1/2-2*γ)*x)| := by
  let K := polynomialKernel γ hp
  let r := 1/2-2*γ
  have hr : 0<r := by dsimp [r]; linarith
  apply (Complex.abs_re_le_norm (inverse (inner K) x)).trans
  rw [inner,inverse_window]
  change ‖inverse (box r) x * inverse K.density x‖ ≤ _
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (norm_inverse_kernel_le_one K x)).trans_eq
  rw [inverse_box hr,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0<2*r)]

theorem innerPolynomial_squared {γ : ℝ} (hp : 0<γ) (hu : γ<1/8) :
    Integrable (fun x => (innerPolynomial γ hp x)^2) ∧ (∫ x, (innerPolynomial γ hp x)^2) ≤ 1 := by
  let a := 2*(1/2-2*γ)
  have ha : 0<a := by dsimp [a]; linarith
  have h₁ (x : ℝ) : innerPolynomial γ hp x^2 ≤ a^2*sineKernel (a*x)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (innerPolynomial_sine hp hu x) 2
    simpa only [a,sq_abs,mul_pow] using! h
  have hi := (W8.integrable_sineKernel_sq.comp_mul_left' ha.ne').const_mul (a^2)
  have hf : Integrable (fun x => innerPolynomial γ hp x^2) :=
    hi.mono' ((innerPolynomial_continuous hp).pow 2).aestronglyMeasurable (ae_of_all _ (fun x => by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using! h₁ x))
  refine ⟨hf,(integral_mono hf hi h₁).trans ?_⟩
  change (∫ x : ℝ, a^2*(fun y : ℝ => sineKernel y^2) (a*x)) ≤ 1
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun y : ℝ => sineKernel y^2) a,W8.integral_sineKernel_sq,smul_eq_mul,mul_one,abs_of_pos (inv_pos.mpr ha)]
  rw [sq,mul_assoc,mul_inv_cancel₀ ha.ne',mul_one]
  dsimp [a]; linarith

theorem innerPolynomial_L2_sq {γ : ℝ} (hp : 0<γ) (hu : γ<1/8) :
    (∫ x, (innerPolynomial γ hp x)^2) ≤ 1 := (innerPolynomial_squared hp hu).2

#print axioms innerPolynomial_L1
#print axioms innerPolynomial_L2_sq
end Work2.Cutoffs
