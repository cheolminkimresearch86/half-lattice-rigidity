module

public import Work2.W8SincTaylor
public import Work2.W8RobustSincIntegral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! The actual normalized sinc-power windows used in Appendix A. -/
open MeasureTheory Set
noncomputable section
namespace Work2.QuantWindows

def numerator (s : ℝ) : ℝ := sineKernel (s/16)^8
def normFactor : ℝ := Real.sqrt (∫ s, numerator s ^ 2)
def v (s : ℝ) : ℝ := numerator s/normFactor
def w (s : ℝ) : ℝ := v s^2

theorem numerator_nonneg (s : ℝ) : 0 ≤ numerator s := by unfold numerator;positivity
theorem numerator_le_one (s : ℝ) : numerator s ≤ 1 := by
  rw [numerator,← Even.pow_abs (by decide : Even 8)]
  exact pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one _)
theorem numerator_continuous : Continuous numerator := (continuous_sineKernel.comp (continuous_id.div_const _)).pow 8

private theorem scaledSq_integrable : Integrable (fun s : ℝ => sineKernel (s/16)^2) :=
  W8.integrable_sineKernel_sq.comp_div (by norm_num : (16:ℝ) ≠ 0)

theorem numerator_le_sineSq (s : ℝ) : numerator s ≤ sineKernel (s/16)^2 := by
  have hh : |sineKernel (s/16)|^6 ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one _)
  have he : |sineKernel (s/16)|^6 = sineKernel (s/16)^6 := Even.pow_abs (by decide : Even 6) _
  rw [he] at hh
  simpa only [numerator,←pow_add] using mul_le_of_le_one_right (sq_nonneg (sineKernel (s/16))) hh

theorem numerator_integrable : Integrable numerator :=
  scaledSq_integrable.mono' numerator_continuous.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_of_nonneg (numerator_nonneg x)] using numerator_le_sineSq x)

theorem numeratorSq_integrable : Integrable (fun s => numerator s^2) :=
  numerator_integrable.mono' (numerator_continuous.pow 2).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _),sq];exact mul_le_of_le_one_right (numerator_nonneg _) (numerator_le_one _))

theorem normFactor_gt_one : 1 < normFactor := by
  let J := Icc (-1:ℝ) 1
  let c : ℝ := (95/96)^16
  have hlow (s : ℝ) (hs : s∈J) : c ≤ numerator s^2 := by
    have hab : |Real.pi*(s/16)| ≤ 1/4 := by
      rw [abs_mul,abs_of_pos Real.pi_pos,abs_div,abs_of_pos (by norm_num : (0:ℝ)<16)]
      have ha := abs_le.mpr (show -1 ≤ s ∧ s ≤ 1 from hs)
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ha),Real.pi_lt_four]
    have hsq : (Real.pi*(s/16))^2 ≤ (1/4:ℝ)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
    have hS : 95/96 ≤ sineKernel (s/16) := by linarith [Cutoffs.sinc_taylor_lower (s/16)]
    simpa only [c,numerator,←pow_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 95/96) hS 16
  have hA := setIntegral_mono_on (μ := (volume:Measure ℝ)) (s := J)
    (f := fun _ : ℝ => c) (g := fun s => numerator s^2)
    (integrableOn_const measure_Icc_lt_top.ne) numeratorSq_integrable.integrableOn measurableSet_Icc hlow
  have hB := setIntegral_le_integral (s:=J) numeratorSq_integrable (ae_of_all _ (fun x => sq_nonneg (numerator x)))
  have hV : volume.real J = 2 := by norm_num [J,measureReal_def,Real.volume_Icc]
  rw [setIntegral_const,hV,smul_eq_mul] at hA
  have hlarge : 1 < ∫ x, numerator x^2 := lt_of_lt_of_le (show 1 < 2*c by norm_num [c]) (hA.trans hB)
  simpa [normFactor] using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hlarge

theorem v_nonneg (s : ℝ) : 0≤v s := div_nonneg (numerator_nonneg _) (by linarith [normFactor_gt_one])
theorem v_le_numerator (s : ℝ) : v s ≤ numerator s :=
  div_le_self (numerator_nonneg _) normFactor_gt_one.le
theorem v_le_one (s : ℝ) : v s ≤ 1 := (v_le_numerator s).trans (numerator_le_one s)
theorem v_continuous : Continuous v := numerator_continuous.div_const _
theorem v_integrable : Integrable v := numerator_integrable.div_const _
theorem w_nonneg (s : ℝ) : 0 ≤ w s := sq_nonneg _
theorem w_le_v (s : ℝ) : w s ≤ v s := by rw [w,sq];exact mul_le_of_le_one_right (v_nonneg _) (v_le_one _)
theorem w_continuous : Continuous w := v_continuous.pow 2
theorem w_integrable : Integrable w := v_integrable.mono' w_continuous.aestronglyMeasurable
  (ae_of_all _ fun s => by simpa only [Real.norm_of_nonneg (w_nonneg s)] using w_le_v s)
theorem v_even (s : ℝ) : v (-s) = v s := by simp [v,numerator,neg_div]
theorem w_even (s : ℝ) : w (-s) = w s := by simp [w,v_even]

theorem integral_w : ∫ s, w s = 1 := by
  simp only [w,v,div_pow,integral_div]
  have hN := Real.sq_sqrt (integral_nonneg (μ := (volume : Measure ℝ)) (fun x : ℝ => sq_nonneg (numerator x)))
  have hn : normFactor^2≠0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one normFactor_gt_one))
  change normFactor^2 = _ at hN
  rw [←hN,div_self hn]

theorem integral_abs_v_le : (∫ s, |v s|) ≤ 16 := by
  simp_rw [abs_of_nonneg (v_nonneg _)]
  have h := integral_mono v_integrable scaledSq_integrable (fun x => (v_le_numerator _).trans (numerator_le_sineSq _))
  have he := Measure.integral_comp_div (fun s : ℝ => sineKernel s^2) 16
  rw [W8.integral_sineKernel_sq] at he
  norm_num at he
  exact h.trans_eq he

#print axioms normFactor_gt_one
#print axioms integral_w
#print axioms integral_abs_v_le
end Work2.QuantWindows
