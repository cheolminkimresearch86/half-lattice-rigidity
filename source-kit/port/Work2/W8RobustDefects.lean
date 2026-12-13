module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic

@[expose] public section

/-! Mixed defect moments in the negative triple estimate. Hölder at
orders 4, 4 and 2 is realized by normalized arithmetic/geometric means;
Cauchy–Schwarz is applied to the actual defective count. -/
open MeasureTheory Set
namespace Work2.W8
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem prod_four_bound (x y z : ℝ) :
    x*y*z^2 ≤ (x^4+y^4+2*z^4)/4 := by
  nlinarith [sq_nonneg (x^2-y^2),sq_nonneg (x*y-z^2)]

/-- The variables A,U,V count the anchor cell and the two double cells.
The number of defective anchored pairs B can be any measurable thinning
bounded by the product A U. Only fourth moments of A,U,V occur. -/
theorem defective_mixed_moment (A U V B : Ω → ℝ) (hA : Measurable A) (hU : Measurable U)
    (hV : Measurable V) (hB : Measurable B) (h0 : ∀ a, 0≤B a) (hv : ∀ a, 0≤V a)
    (hle : ∀ a, B a ≤ A a*U a) (hI : Integrable B P)
    (hAI : Integrable (fun a => A a^4) P) (hUI : Integrable (fun a => U a^4) P)
    (hVI : Integrable (fun a => V a^4) P)
    (hA4 : (∫ a, A a^4 ∂P) ≤ 5^4) (hU4 : (∫ a, U a^4 ∂P) ≤ 10^4)
    (hV4 : (∫ a, V a^4 ∂P) ≤ 10^4) :
    (∫ a, B a*V a ∂P) ≤ Real.sqrt (5000*∫ a, B a ∂P) := by
  let G (a : Ω) := 2*(A a)^4 + (1/8)*(U a)^4 + (1/4)*(V a)^4
  have hiG : Integrable G P := ((hAI.const_mul _).add (hUI.const_mul _)).add (hVI.const_mul _)
  have hG (a : Ω) : B a*(V a)^2 ≤ G a := by
    apply (mul_le_mul_of_nonneg_right (hle a) (sq_nonneg _)).trans
    dsimp [G]
    nlinarith [prod_four_bound (A a/5) (U a/10) (V a/10)]
  have hGnorm (a : Ω) : ‖B a*(V a)^2‖ ≤ G a := by rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (h0 a) (sq_nonneg _))]; exact hG a
  have hiM : Integrable (fun a => B a*(V a)^2) P := hiG.mono'
    ((hB.mul (hV.pow_const 2)).aestronglyMeasurable) (ae_of_all P hGnorm)
  have hM := integral_mono hiM hiG hG
  rw [show (∫ a, G a ∂P)=2*(∫ a,A a^4 ∂P)+(1/8)*(∫ a,U a^4 ∂P)+(1/4)*(∫ a,V a^4 ∂P) by
    dsimp [G]
    rw [integral_add (f:=fun x => 2*A x^4 + (1/8)*U x^4) (g:=fun x => (1/4)*V x^4) ((hAI.const_mul _).add (hUI.const_mul _)) (hVI.const_mul _),
      integral_add (f:=fun x=>2*A x^4) (g:=fun x=>(1/8)*U x^4) (hAI.const_mul _) (hUI.const_mul _)]
    simp only [integral_const_mul]] at hM
  have hM' : (∫ a,B a*(V a)^2 ∂P) ≤ 5000 := by linarith
  let f (a : Ω) := Real.sqrt (B a)
  let g (a : Ω) := f a*V a
  have hf (a : Ω) : f a ^ 2=B a := Real.sq_sqrt (h0 a)
  have hg (a : Ω) : g a ^ 2=B a*(V a)^2 := by dsimp only [g]; rw [mul_pow,hf]
  have hmF : Measurable f := Real.continuous_sqrt.measurable.comp hB
  have hLpF : MemLp f 2 P := (memLp_two_iff_integrable_sq hmF.aestronglyMeasurable).2 (by simpa only [hf] using! hI)
  have hLpG : MemLp g 2 P := (memLp_two_iff_integrable_sq (hmF.mul hV).aestronglyMeasurable).2 (by change Integrable (fun a => g a ^ 2) P; simpa only [hg] using! hiM)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=P) Real.HolderConjugate.two_two
    (ae_of_all P fun a => Real.sqrt_nonneg (B a))
    (ae_of_all P fun a => mul_nonneg (show 0≤f a from Real.sqrt_nonneg _) (hv a))
    (by simpa using! hLpF) (by simpa using! hLpG)
  change (∫ a, f a*g a ∂P) ≤ _ at hCS
  change (∫ a,f a*g a ∂P) ≤ (∫ a,(f a) ^ (2:ℝ) ∂P) ^ (1/(2:ℝ)) * (∫ a,(g a) ^ (2:ℝ) ∂P) ^ (1/(2:ℝ)) at hCS
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow] at hCS
  have hfg (a : Ω) : f a*g a=B a*V a := by dsimp only [g]; rw [←mul_assoc,←sq,hf]
  simp only [hfg,hf,hg] at hCS
  rw [mul_comm 5000,Real.sqrt_mul (integral_nonneg h0)]
  exact hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM') (Real.sqrt_nonneg _))

#print axioms defective_mixed_moment
end Work2.W8
