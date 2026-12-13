module

public import Work2.W8Taper
public import Work2.W8SincTaylor
public import Work2.W8RobustSincIntegral
public import Work2.W8ExactPairing

@[expose] public section

/-! The actual strict test used for the small-M branch and large-epsilon branch.
It works for general stationary processes and uses only the second local moment
and the second occurrence-factorial matching condition. -/
open MeasureTheory Set Filter
open scoped FourierTransform ContDiff
noncomputable section
namespace Work2.Cutoffs

def smallPairTest : SchwartzMap ℝ ℂ := sincSquareTaper (1/4) (1/1000) (by norm_num) (by norm_num)
def smallPairWeight (x : ℝ) := sineKernel (x/2)^2 * chi (x/1000)

theorem smallPairTest_apply (x : ℝ) : smallPairTest x = (smallPairWeight x:ℂ) := by
  rw [smallPairTest,sincSquareTaper_apply]
  simp only [smallPairWeight,show 2*(1/4:ℝ)*x = x/2 by ring,show (1/1000:ℝ)*x = x/1000 by ring]

theorem smallPairTest_band :
    tsupport (𝓕 (smallPairTest : ℝ → ℂ)) ⊆ Icc (-(501/1000):ℝ) (501/1000) := by
  convert! sincSquareTaper_band (1/4) (1/1000) (by norm_num) (by norm_num) using 2 <;> norm_num

theorem smallPairWeight_nonneg (x : ℝ) : 0≤smallPairWeight x :=
  mul_nonneg (sq_nonneg _) (chi_nonneg _)

theorem smallPairWeight_lower {x : ℝ} (hx : |x| ≤ 1/2) : 1/2 ≤ smallPairWeight x := by
  have hp : |Real.pi*(x/2)| ≤ 1 := by
    rw [abs_mul,abs_of_pos Real.pi_pos,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx),Real.pi_lt_four]
  have hh : (Real.pi*(x/2))^2 ≤ 1 := by simpa only [sq_abs,one_pow] using! pow_le_pow_left₀ (abs_nonneg _) hp 2
  have hS : 5/6 ≤ sineKernel (x/2) := by linarith [sinc_taylor_lower (x/2)]
  have hb := (abs_le.mp (chi_error (x/1000))).2
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<1000)] at hb
  have hχ : 99/100 ≤ chi (x/1000) := by
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx),Real.pi_lt_four]
  have h := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5/6) hS 2) hχ (by norm_num) (sq_nonneg _)
  exact (by norm_num : (1/2:ℝ) ≤ (5/6)^2*(99/100)).trans h

theorem smallPairWeight_le (x : ℝ) : smallPairWeight x ≤ sineKernel (x/2)^2 :=
  mul_le_of_le_one_right (sq_nonneg _) (chi_le_one _)

theorem smallPair_reference_upper : pairReferenceValue smallPairTest ≤ 2 := by
  have hi : Integrable (fun x : ℝ => sineKernel (x/2)^2) :=
    W8.integrable_sineKernel_sq.comp_div (by norm_num : (2:ℝ)≠0)
  have hweight (x : ℝ) : 0 ≤ 1-sineKernel x^2 := by
    have h := pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one x) (n := 2)
    rw [sq_abs] at h;linarith
  have H (x : ℝ) : |(smallPairTest x).re*(1-sineKernel x^2)| ≤ sineKernel (x/2)^2 := by
    rw [smallPairTest_apply,Complex.ofReal_re,abs_of_nonneg (mul_nonneg (smallPairWeight_nonneg _) (hweight _))]
    exact (mul_le_of_le_one_right (smallPairWeight_nonneg _) (by linarith [sq_nonneg (sineKernel x)])).trans (smallPairWeight_le _)
  have hI : Integrable (fun x => (smallPairTest x).re*(1-sineKernel x^2)) :=
    hi.mono' (by apply Continuous.aestronglyMeasurable;fun_prop) (ae_of_all _ H)
  have hb := integral_mono hI hi (fun x => (le_abs_self _).trans (H x))
  have ht := Measure.integral_comp_div (fun x : ℝ => sineKernel x^2) 2
  rw [W8.integral_sineKernel_sq] at ht
  norm_num at ht
  exact hb.trans_eq ht

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Model.Config}

theorem small_pair_mass_le_four (hX : Measurable X) (hs : Model.Stationary P X)
    (hm : Model.LocalMoment P X 2) (h₂ : Model.Matches P X 2) {d : ℝ} (hd : d≤1/2) :
    (Model.factorialPairReduced P X).real (Icc (-d) d) ≤ 4 := by
  let μ := Model.factorialPairReduced P X
  haveI : IsFiniteMeasureOnCompacts μ := Model.finiteOnCompacts_factorialPairReduced hX hm
  have hi := W8.integrable_schwartz_factorial hX hs hm smallPairTest
  have hmatch := W8.factorial_match_strict hX hs hm h₂ smallPairTest
    (by norm_num : (501/1000:ℝ)<1) smallPairTest_band hi
  have he : (∫ x, (smallPairTest x).re ∂μ) = pairReferenceValue smallPairTest := by
    rw [W8.pairReference_re,←hmatch]
    exact integral_re hi
  let B := Icc (-d) d
  have hB : Integrable (B.indicator (fun _ => (1/2:ℝ))) μ := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hle (x : ℝ) : B.indicator (fun _ => (1/2:ℝ)) x ≤ (smallPairTest x).re := by
    rw [smallPairTest_apply,Complex.ofReal_re]
    by_cases hx : x∈B
    · rw [indicator_of_mem hx]
      exact smallPairWeight_lower ((abs_le.mpr hx).trans hd)
    · rw [indicator_of_notMem hx]; exact smallPairWeight_nonneg x
  have h := integral_mono hB hi.re hle
  rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,RCLike.re_eq_complex_re,he] at h
  change μ.real B ≤ 4
  linarith [smallPair_reference_upper]

#print axioms sincSquareTaper_band
#print axioms smallPairWeight_lower
#print axioms smallPair_reference_upper
#print axioms small_pair_mass_le_four
end Work2.Cutoffs
