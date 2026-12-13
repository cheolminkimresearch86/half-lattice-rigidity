module

public import Work2.W8KernelDecay
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-! Weak second derivative in the ordinary distributional sense. Both endpoint
terms vanish in each integration by parts, for every twice continuously
differentiable real test, including every compactly supported smooth test. -/
open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace Work2.Cutoffs

def polynomialWeakSecond : ℝ → ℝ := (Icc (-1:ℝ) 1).indicator quarticDD

private theorem zeroExtended_integral (f g : ℝ→ℝ) :
    (∫ x, (Icc (-1:ℝ) 1).indicator f x*g x) = ∫ x in (-1:ℝ)..1,f x*g x := by
  have he (x : ℝ) : (Icc (-1:ℝ) 1).indicator f x*g x=(Icc (-1:ℝ) 1).indicator (fun t => f t*g t) x := by
    by_cases hx : x∈Icc (-1:ℝ) 1 <;> simp [hx]
  simp only [he,integral_indicator measurableSet_Icc,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),integral_Icc_eq_integral_Ioc]

theorem polynomial_weak_second (f : ℝ→ℝ) (hf : ContDiff ℝ 2 f) :
    (∫ x, polynomialDensity x*iteratedDeriv 2 f x)=∫ x, polynomialWeakSecond x*f x := by
  rw [polynomialDensity,polynomialWeakSecond,zeroExtended_integral,zeroExtended_integral]
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf₁ : Differentiable ℝ (iteratedDeriv 1 f) := hf.differentiable_iteratedDeriv (m:=1) (by norm_num)
  have hsecond : iteratedDeriv 2 f = deriv (iteratedDeriv 1 f) := iteratedDeriv_succ
  have hcFirst : Continuous (deriv f) := by simpa only [iteratedDeriv_one] using! hf.continuous_iteratedDeriv 1 (by norm_num)
  have h₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=(-1:ℝ)) (b:=1)
    (fun x _ => quartic_deriv x) (fun x _ => (hf₁ x).hasDerivAt)
    ((by unfold quarticD;fun_prop : Continuous quarticD).intervalIntegrable _ _)
    (hsecond ▸ (hf.continuous_iteratedDeriv 2 le_rfl).intervalIntegrable (-1:ℝ) 1)
  have h₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=(-1:ℝ)) (b:=1)
    (fun x _ => quarticD_deriv x) (fun x _ => (hfd x).hasDerivAt)
    ((by unfold quarticDD;fun_prop : Continuous quarticDD).intervalIntegrable _ _)
    (hcFirst.intervalIntegrable _ _)
  rw [←hsecond] at h₁
  simp only [show quartic 1=0 by norm_num [quartic],show quartic (-1)=0 by norm_num [quartic],show quarticD 1=0 by norm_num [quarticD],
    show quarticD (-1)=0 by norm_num [quarticD],zero_mul,sub_zero,zero_sub,iteratedDeriv_one] at h₁ h₂
  linarith

theorem polynomialWeakSecond_L1 : Integrable polynomialWeakSecond ∧ (∫ x, |polynomialWeakSecond x|)≤15 := by
  have hc : Continuous quarticDD := by unfold quarticDD;fun_prop
  refine ⟨(integrable_indicator_iff measurableSet_Icc).2 (hc.continuousOn.integrableOn_compact isCompact_Icc),?_⟩
  have he (x : ℝ) : |polynomialWeakSecond x|=(Icc (-1:ℝ) 1).indicator (fun y => |quarticDD y|) x := by
    by_cases hx : x∈Icc (-1:ℝ) 1 <;> simp [polynomialWeakSecond,hx]
  simp only [he,integral_indicator measurableSet_Icc]
  exact polynomial_weak_second_L1

#print axioms polynomial_weak_second
#print axioms polynomialWeakSecond_L1
end Work2.Cutoffs
