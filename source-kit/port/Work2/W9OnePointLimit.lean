module

public import Work2.Model
public import Work2.W9OnePoint
public import Work2.W10ZetaOrder

@[expose] public section

/-! The cumulative unrestricted one-point limit, including its realization for
the actual multiplicity-labelled zeta ordinate sequence. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace Work2.W10.Ordinates

private theorem endpoint_rate :
    Tendsto (fun V : ℝ => (1+Real.log (2+V))/V) atTop (𝓝 0) := by
  have hinv := (tendsto_inv_atTop_zero : Tendsto (fun V : ℝ => V⁻¹) atTop (𝓝 0))
  have hshift : Tendsto (fun V : ℝ => 2+V) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have hlog : Tendsto (fun V : ℝ => Real.log V/V) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 := (tendsto_const_nhds (x:=(1:ℝ))).add (hinv.const_mul 2)
  have hh := hinv.add ((hlog.comp hshift).mul h2)
  simp only [mul_zero,add_zero,zero_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with V hv
  change V⁻¹ + Real.log (2+V)/(2+V)*(1+2*V⁻¹) = _
  field_simp [(by linarith : 2+V≠0),hv.ne'] <;> ring

theorem centerExpectation_limit (Y : Ordinates) (hg : Y.SignedCellGrowth)
    (hN : Tendsto (fun V : ℝ => ((Y.prefixSites V).card:ℝ)/V) atTop (𝓝 1))
    (F : SchwartzMap ℝ ℂ) :
    Tendsto (Y.centerExpectation F) atTop (𝓝 (∫ x,F x)) := by
  obtain ⟨C,hC,hb⟩ := Y.one_point_endpoint hg F
  let E := fun V : ℝ => (Y.centerMass F V-((Y.prefixSites V).card:ℂ)*(∫ x,F x))/(V:ℂ)
  have hnorm : Tendsto (fun V => ‖E V‖) atTop (𝓝 0) := by
    have hrate := endpoint_rate.const_mul C
    simp only [mul_zero] at hrate
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) _ hrate
    filter_upwards [eventually_gt_atTop (0:ℝ)] with V hv
    dsimp [E]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (hb V hv.le) hv.le
  have hE := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hh := (Complex.continuous_ofReal.tendsto _).comp hN
  have h := hE.add (hh.mul_const (∫ x,F x))
  simp only [Complex.ofReal_one,one_mul,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with V hv
  change (_ - _*_)/(V:ℂ) + ((((Y.prefixSites V).card:ℝ)/V:ℝ):ℂ)*_ = _
  rw [Complex.ofReal_div,Complex.ofReal_natCast]
  unfold centerExpectation
  ring

end Work2.W10.Ordinates
namespace Work2.Arithmetic
open Work2.W10 Work2.Model

theorem first_translated_correlations (hN : normalizedCounting) (hg : (ordinates hN).SignedCellGrowth)
    (F : SchwartzMap (Coordinates 1) ℂ) :
    let Y := ordinates hN
    Tendsto (fun V : ℝ => (∫ u in Set.Ioc 0 V, ∑' p : W10.Ordinates.SignedLabel,
      F (fun _ => Y.signed p-u))/(V:ℂ)) atTop (𝓝 (∫ x : Coordinates 1,F x)) := by
  let e := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm F
  have h := (ordinates hN).centerExpectation_limit hg (normalized_enumeration hN) f
  have hI : (∫ x,f x) = ∫ x : Coordinates 1,F x := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).integral_comp' F
  rw [← hI]
  exact h

#print axioms first_translated_correlations
end Work2.Arithmetic
