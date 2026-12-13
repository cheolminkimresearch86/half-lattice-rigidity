module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! Integrating the pointwise Stirling error on an arbitrary physical height interval.
The primitive is the cumulative Riemann–von Mangoldt main term. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Set MeasureTheory intervalIntegral
namespace Work2.Arithmetic.CountBridge

def countMain (t : ℝ) : ℝ := (t*Real.log (t/(2*Real.pi))-t)/(2*Real.pi)
def countDerivative (t : ℝ) : ℝ := Real.log (t/(2*Real.pi))/(2*Real.pi)

theorem countMain_printed {T : ℝ} (hT : 0<T) :
    countMain T = T/(2*Real.pi)*Real.log (T/(2*Real.pi*Real.exp 1)) := by
  rw [show T/(2*Real.pi*Real.exp 1)=(T/(2*Real.pi))/Real.exp 1 by ring,
    Real.log_div (by positivity) (Real.exp_pos _).ne',Real.log_exp,countMain]
  ring

theorem countMain_deriv {t : ℝ} (ht : 0<t) : HasDerivAt countMain (countDerivative t) t := by
  have he : HasDerivAt (fun x : ℝ => Real.log (x/(2*Real.pi))) t⁻¹ t := by
    have h := (Real.hasDerivAt_log (show t/(2*Real.pi)≠0 by positivity)).comp t ((hasDerivAt_id t).div_const (2*Real.pi))
    change HasDerivAt (Real.log ∘ fun x:ℝ=>x/(2*Real.pi)) t⁻¹ t
    convert h using 1 <;> first | rfl | field_simp

  have h := (((hasDerivAt_id t).mul he).sub (hasDerivAt_id t)).div_const (2*Real.pi)
  unfold countMain countDerivative
  simpa [ht.ne'] using h

theorem countMain_increment {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    (∫ x in a..b,countDerivative x)=countMain b-countMain a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx;rw [uIcc_of_le hab] at hx;exact countMain_deriv (ha.trans_le hx.1)
  · apply ContinuousOn.intervalIntegrable
    intro x hx;rw [uIcc_of_le hab] at hx
    have hx0 := ha.trans_le hx.1
    unfold countDerivative
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)

theorem integral_stirling_error (μ : ℝ→ℝ) (hμ : Continuous μ) {C a b : ℝ}
    (h : ∀ x : ℝ,1≤x → |μ x-countDerivative x|≤C/x^2) (ha : 1≤a) (hab : a≤b) :
    |(∫ x in a..b,μ x)-(countMain b-countMain a)|≤|C|/a := by
  have ha0 := zero_lt_one.trans_le ha
  have hb0 := ha0.trans_le hab
  have hcont : ContinuousOn countDerivative (uIcc a b) := by
    intro x hx;rw [uIcc_of_le hab] at hx
    have hx0 := ha0.trans_le hx.1
    unfold countDerivative
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hmajor : ContinuousOn (fun x:ℝ=>|C|/x^2) (uIcc a b) := by
    intro x hx;rw [uIcc_of_le hab] at hx
    exact (continuousAt_const.div (continuousAt_id.pow _) (pow_ne_zero _ (ha0.trans_le hx.1).ne')).continuousWithinAt
  rw [←countMain_increment ha0 hab,←intervalIntegral.integral_sub (hμ.intervalIntegrable _ _) hcont.intervalIntegrable]
  apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
  apply (intervalIntegral.integral_mono_on hab ((hμ.continuousOn.sub hcont).abs.intervalIntegrable)
    hmajor.intervalIntegrable (fun x hx => (h x (ha.trans hx.1)).trans
        (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _)))).trans
  have hprim : (∫ x in a..b,|C|/x^2) = -|C|/b-(-|C|/a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x:ℝ=> -|C|/x) _ hmajor.intervalIntegrable
    intro x hx;rw [uIcc_of_le hab] at hx
    have hx0 := (ha0.trans_le hx.1).ne'
    convert (hasDerivAt_const x (-|C|)).div (hasDerivAt_id x) hx0 using 1 <;> first | rfl | simp [id_eq] | ring
  rw [hprim]
  calc _ = |C|/a-|C|/b := by ring
       _ ≤ _ := sub_le_self _ (div_nonneg (abs_nonneg C) hb0.le)

#print axioms countMain_increment
#print axioms integral_stirling_error
end Work2.Arithmetic.CountBridge
