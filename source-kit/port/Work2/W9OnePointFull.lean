module

public import Work2.ArithmeticPhysicalBase

public import Work2.W9OnePointLimit
public import Work2.W10FullHeight

@[expose] public section

/-! The finite collection of actual positive zeros of height at most one, with
both signs, changes the translated expectation by O_F(1/V). -/
noncomputable section
open Filter Finset Set MeasureTheory
open scoped Topology
namespace Work2.Arithmetic
open Work2.W10 Work2.Model

private theorem low_single_bound (t V : ℝ) (hV : 0≤V) (F : SchwartzMap ℝ ℂ) :
    ‖∫ u in Set.Ioc 0 V,F (t-u)‖ ≤ ∫ x,‖F x‖ := by
  apply (norm_integral_le_integral_norm _).trans
  rw [←intervalIntegral.integral_of_le hV,intervalIntegral.integral_comp_sub_left (fun x => ‖F x‖),
    sub_zero,intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_le_integral F.integrable.norm (Filter.Eventually.of_forall (fun _ => norm_nonneg _))

def lowMass (h : normalizedCounting) (F : SchwartzMap ℝ ℂ) (V : ℝ) :=
  ∑ p : LowSigned, ∫ u in Set.Ioc 0 V,F (fullSignedLocation h (.inl p)-u)

theorem full_mass_split (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (F : SchwartzMap ℝ ℂ) (V : ℝ) (hV : 0≤V) :
    (∫ u in Set.Ioc 0 V,∑' p : FullSigned,F (fullSignedLocation h p-u)) =
      lowMass h F V + (ordinates h).centerMass F V := by
  classical
  let term (p : FullSigned) (u : ℝ) := F (fullSignedLocation h p-u)
  let J (p : FullSigned) := ∫ u in Set.Ioc 0 V,term p u
  let A (p : FullSigned) := ∫ u in Set.Ioc 0 V, ‖term p u‖
  have hi p : IntegrableOn (term p) (Set.Ioc 0 V) :=
    (F.continuous.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hl : Summable (A ∘ Sum.inl) := (hasSum_fintype _).summable
  have hr : Summable (A ∘ Sum.inr) := (ordinates h).translated_norm_summable V hV hg F
  have hs : Summable A := (hl.hasSum.sum (f:=A) hr.hasSum).summable
  have hJ : Summable (J ∘ Sum.inr) := hr.of_norm_bounded (fun p => norm_integral_le_integral_norm _)
  change (∫ u in Set.Ioc 0 V,∑' p,term p u) = _
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  change (∑' p,J p) = _
  rw [Summable.tsum_sum (f:=J) ((hasSum_fintype _).summable) hJ,tsum_fintype]
  congr 1
  exact integral_tsum_of_summable_integral_norm (fun p => hi (.inr p)) hr

theorem full_one_point_limit (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (F : SchwartzMap (Coordinates 1) ℂ) :
    Tendsto (fun V : ℝ => (∫ u in Set.Ioc 0 V,∑' p : FullSigned,F (fun _ => fullSignedLocation h p-u))/(V:ℂ))
      atTop (𝓝 (∫ x : Coordinates 1,F x)) := by
  let e := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm F
  let C := (Fintype.card LowSigned:ℝ)*(∫ x,‖f x‖)
  have hbound (V : ℝ) (hv : 0≤V) : ‖lowMass h f V‖ ≤ C := by
    apply (norm_sum_le _ _).trans
    calc _ ≤ ∑ _p : LowSigned,(∫ x,‖f x‖) := Finset.sum_le_sum fun p _ => low_single_bound _ V hv f
         _ = _ := by simp [C]
  have ht : Tendsto (fun V : ℝ => lowMass h f V/(V:ℂ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hrate := tendsto_inv_atTop_zero.const_mul C
    simp only [mul_zero] at hrate
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ hrate
    filter_upwards [eventually_gt_atTop (0:ℝ)] with V hV
    change ‖lowMass h f V/(V:ℂ)‖≤ C*V⁻¹
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hV,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hbound V hV.le) hV.le
  have hh := ht.add (first_translated_correlations h hg F)
  simp only [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with V hV
  change _/(V:ℂ) + (ordinates h).centerMass f V/(V:ℂ) =
    (∫ u in Set.Ioc 0 V,∑' p : FullSigned,f (fullSignedLocation h p-u))/(V:ℂ)
  rw [full_mass_split h hg f V hV.le,add_div]

#print axioms full_one_point_limit
end Work2.Arithmetic
