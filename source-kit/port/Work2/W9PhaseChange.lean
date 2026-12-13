module

public import Work2.W9SignedTest
public import Work2.W9PeriodicCells

@[expose] public section

/-! Exact phase substitution for the actual periodized zero process and
uniform integral control of the endpoint weights. -/
noncomputable section
open Set MeasureTheory
namespace Work2.Arithmetic
open Model

def perTest {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (V : ℝ) : ℂ :=
  if hV : 0<V then ∫ z,(periodicZeta V hV z).factorialSum F ∂Suspension.phaseLaw else 0

theorem phase_realization {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) {V : ℝ} (hV : 0<V) :
    perTest F V = (∫ u in Ioc 0 V,tupleSum (fun p => repeatedLocation V p-u) F)/(V:ℂ) := by
  let f := fun z : ℝ => (periodicZeta V hV z).factorialSum F
  have h (u : ℝ) : f (1-u/V) = tupleSum (fun p => repeatedLocation V p-u) F := by
    have hp := Periodization.periodic V hV (baseLocations V) (-(u/V))
    have hf : f (1-u/V) = f (-(u/V)) := by
      dsimp [f,periodicZeta];rw [show 1-u/V = -(u/V)+1 by ring,hp]
    rw [hf]
    dsimp [f,periodicZeta]
    rw [Periodization.factorial]
    apply tsum_congr;intro l
    congr 1;ext i
    unfold Periodization.pos repeatedLocation
    field_simp <;> ring
  rw [perTest,dif_pos hV]
  change (∫ z in Ioc 0 1,f z) = _
  simp_rw [← h]
  rw [← intervalIntegral.integral_of_le hV.le,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have hw := intervalIntegral.integral_comp_div (a:=0) (b:=V) (fun z => f (1-z)) hV.ne'
  simp only [zero_div,div_self hV.ne',intervalIntegral.integral_comp_sub_left,sub_self,sub_zero] at hw
  rw [hw,Complex.real_smul]
  field_simp [Complex.ofReal_ne_zero.mpr hV.ne']

def endWeight (u : ℝ) := 1/(1+|u|)^2
theorem endWeight_nonneg (u : ℝ) : 0≤endWeight u := by unfold endWeight;positivity
theorem endWeight_integrable : Integrable endWeight := by
  have h : Integrable (fun x : ℝ => (1+‖x‖)^(-(2:ℝ))) :=
    integrable_one_add_norm (by simp : (Module.finrank ℝ ℝ : ℝ)<2)
  have he (x : ℝ) : (1+‖x‖)^(-(2:ℝ))=endWeight x := by
    rw [Real.rpow_neg (by positivity),show (1+‖x‖)^(2:ℝ)=(1+‖x‖)^2 from Real.rpow_natCast _ 2,Real.norm_eq_abs]
    simp [endWeight,one_div]
  simpa only [he] using h

theorem endWeight_integrableOn (V : ℝ) :
    IntegrableOn (fun u => endWeight u+endWeight (V-u)) (Ioc 0 V) := by
  apply endWeight_integrable.integrableOn.add
  have hc : Continuous (fun u : ℝ => endWeight (V-u)) := by unfold endWeight;exact continuous_const.div (by fun_prop) (fun x => by positivity)
  exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem integral_endWeights {V : ℝ} (hv : 0≤V) :
    (∫ u in Ioc 0 V,endWeight u+endWeight (V-u)) ≤ 2*(∫ u : ℝ,endWeight u) := by
  have hc : Continuous (fun u : ℝ => endWeight (V-u)) := by unfold endWeight;exact continuous_const.div (by fun_prop) (fun x => by positivity)
  rw [integral_add endWeight_integrable.integrableOn (hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  rw [← intervalIntegral.integral_of_le hv,← intervalIntegral.integral_of_le hv,
    intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,intervalIntegral.integral_of_le hv]
  have hb := setIntegral_le_integral (s:=Ioc 0 V) endWeight_integrable (Filter.Eventually.of_forall endWeight_nonneg)
  linarith

#print axioms phase_realization
#print axioms integral_endWeights
end Work2.Arithmetic
