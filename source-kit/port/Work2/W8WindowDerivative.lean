module

public import Work2.W8QuantWindows
public import Work2.W8RobustTripleEnvelope
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-! A direct physical-space proof of the printed derivative energy bound.
Integrating Bernoulli's inequality on [-3,3] gives the stronger normalization
needed for the elementary argument. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Work2.QuantWindows

theorem sine_differentiable : Differentiable ℝ sineKernel := by
  intro x
  by_cases hx : x=0
  · subst x
    apply HasDerivAt.differentiableAt (f' := 0)
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add,sineKernel_zero,smul_eq_mul]
    apply squeeze_zero_norm' (a := fun t : ℝ => Real.pi^2/6*|t|)
    · apply Eventually.of_forall
      intro t
      rw [Real.norm_eq_abs,abs_mul,abs_inv,abs_of_nonpos (sub_nonpos.mpr ((le_abs_self _).trans (abs_sineKernel_le_one t)))]
      by_cases ht : t=0
      · simp [ht]
      have h := Cutoffs.sinc_taylor_lower t
      rw [←div_eq_inv_mul,div_le_iff₀ (abs_pos.mpr ht)]
      nlinarith [sq_abs t]
    · simpa using! ((by fun_prop : Continuous (fun t : ℝ => Real.pi^2/6*|t|)).continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  · have he : sineKernel =ᶠ[𝓝 x] (fun t : ℝ => Real.sin (Real.pi*t)/(Real.pi*t)) :=
      (eventually_ne_nhds hx).mono (fun _ ht => sineKernel_of_ne_zero ht)
    exact ((Real.differentiableAt_sin.comp x ((differentiableAt_const Real.pi).mul differentiableAt_id)).div
      ((differentiableAt_const Real.pi).mul differentiableAt_id) (mul_ne_zero Real.pi_ne_zero hx)).congr_of_eventuallyEq he

theorem normalization_sq_lower : 4 ≤ normFactor^2 := by
  have hN : normFactor^2=(∫ s, numerator s^2) := Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg _))
  rw [hN]
  let a := Real.pi^2/96
  have hl (s : ℝ) : 1 - a*s^2 ≤ numerator s^2 := by
    have h := one_add_mul_sub_le_pow (a:=sineKernel (s/16)) (abs_le.mp (abs_sineKernel_le_one _)).1 16
    norm_num only [Nat.cast_ofNat] at h
    change 1-Real.pi^2/96*s^2 ≤ (sineKernel (s/16)^8)^2
    rw [←pow_mul]
    nlinarith [Cutoffs.sinc_taylor_lower (s/16)]
  have hI : (∫ s in (-3:ℝ)..3, 1-a*s^2) = 6-18*a := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const ((by fun_prop : Continuous (fun s : ℝ => a*s^2)).intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow]
    norm_num
    ring
  have hle := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (-3:ℝ)≤3)
    ((by fun_prop : Continuous (fun s : ℝ => 1-a*s^2)).intervalIntegrable _ _)
    ((numerator_continuous.pow 2).intervalIntegrable _ _) (fun s _ => hl s)
  rw [hI,intervalIntegral.integral_of_le (by norm_num)] at hle
  have hb := setIntegral_le_integral (s:=Ioc (-3:ℝ) 3) numeratorSq_integrable (ae_of_all _ (fun s => sq_nonneg (numerator s)))
  have hpi : Real.pi^2 ≤ (3.15:ℝ)^2 := pow_le_pow_left₀ Real.pi_pos.le (by linarith [Real.pi_lt_d4]) 2
  dsimp [a] at hle
  nlinarith

theorem v_differentiable : Differentiable ℝ v := ((sine_differentiable.comp (differentiable_id.div_const _)).pow 8).div_const _

theorem derivative_window_energy :
    Integrable (fun x => deriv v x ^ 2) ∧ (∫ x, deriv v x ^ 2) ≤ (Real.pi/2)^2 := by
  have hN : 0<normFactor := by linarith [normFactor_gt_one]
  let C := (Real.pi/4/normFactor)^2
  have hpt (x : ℝ) : (deriv v x)^2 ≤ C*sineKernel (x/16)^2 := by
    have hd := (sine_differentiable (x/16)).hasDerivAt.comp x ((hasDerivAt_id x).div_const 16)
    have hv := ((hd.pow 8).div_const normFactor).deriv
    change deriv v x = _ at hv
    have hs : |deriv sineKernel (x/16)|≤Real.pi/2 := norm_deriv_le_of_lip' (f:=sineKernel) (x₀:=x/16) (C:=Real.pi/2) (by positivity)
      (Eventually.of_forall (fun y => W8.sinc_global_lipschitz y (x/16)))
    have hpow : |sineKernel (x/16)|^7 ≤ |sineKernel (x/16)| := by
      simpa only [pow_one] using! pow_le_pow_of_le_one (abs_nonneg _) (abs_sineKernel_le_one _) (by norm_num : 1≤7)
    have hb : |deriv v x| ≤ Real.pi/4/normFactor*|sineKernel (x/16)| := by
      rw [hv,abs_div,abs_of_pos hN]
      simp only [abs_mul,abs_pow,abs_div,abs_one,id_eq,Nat.cast_ofNat]
      norm_num
      apply (div_le_iff₀ hN).2
      have hm := mul_le_mul hpow hs (abs_nonneg _) (abs_nonneg _)
      convert! mul_le_mul_of_nonneg_left hm (by norm_num : 0≤(1/2:ℝ)) using 1 <;> field_simp [hN.ne'] <;> ring
    simpa only [sq_abs,mul_pow,C] using! pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hi := (W8.integrable_sineKernel_sq.comp_div (by norm_num : (16:ℝ)≠0)).const_mul C
  have hf := hi.mono' ((measurable_deriv v).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using! hpt x)
  refine ⟨hf,(integral_mono hf hi hpt).trans ?_⟩
  have h := Measure.integral_comp_div (fun x : ℝ => sineKernel x^2) 16
  rw [W8.integral_sineKernel_sq] at h
  norm_num at h
  rw [integral_const_mul,h]
  dsimp [C]
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hN)]
  nlinarith [mul_nonneg (sq_nonneg Real.pi) (sub_nonneg.mpr normalization_sq_lower)]

#print axioms normalization_sq_lower
#print axioms derivative_window_energy
end Work2.QuantWindows
