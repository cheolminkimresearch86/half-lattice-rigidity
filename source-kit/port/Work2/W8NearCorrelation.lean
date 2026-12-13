module

public import Work2.W8NearMoment
public import Work2.W8WindowCorrelation
public import Work2.W8CutoffCellMass

@[expose] public section

/-! The autocorrelation of the actual positive window recovers all
near pairs up to the explicit finite-width error. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Work2.W8
open Model QuantWindows

def vOverlap (s : ℝ) := ∫ r, v r*v (r+s)

theorem continuous_vOverlap : Continuous vOverlap := by
  have he : vOverlap=fun s => (inverseWeight vSpectrum s).re := by
    funext s
    have h := vCorrelation_inverse s
    rw [Cutoffs.inverse_eq_inverseWeight] at h
    exact (congrArg Complex.re h).symm
  rw [he];exact Complex.continuous_re.comp (continuous_inverseWeight vSpectrum_integrable)

theorem scaled_overlap {L : ℝ} (hL : 0<L) (u : ℝ) :
    (∫⁻ x, windowWeight L x*windowWeight L (x+u))=ENNReal.ofReal (L*vOverlap (u/L)) := by
  let f (s : ℝ) := v s*v (s+u/L)
  have hi : Integrable f := v_integrable.mono' (v_continuous.mul (v_continuous.comp (continuous_id.add continuous_const))).aestronglyMeasurable
    (ae_of_all _ fun s => by
      change ‖v s*v (s+u/L)‖≤v s
      rw [Real.norm_of_nonneg (mul_nonneg (v_nonneg _) (v_nonneg _))]
      exact mul_le_of_le_one_right (v_nonneg _) (v_le_one _))
  have hF : L*vOverlap (u/L)=∫ x,f (x/L) := by
    rw [Measure.integral_comp_div f,abs_of_pos hL,smul_eq_mul];rfl
  rw [hF,ofReal_integral_eq_lintegral_ofReal (hi.comp_div hL.ne') (ae_of_all _ fun _ => mul_nonneg (v_nonneg _) (v_nonneg _))]
  apply lintegral_congr
  intro x
  dsimp only [f,windowWeight]
  rw [ENNReal.ofReal_mul (v_nonneg _),add_div]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem nearPairMass_mean (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {L : ℝ} (hL : 0<L) (δ : ℝ) :
    (∫⁻ ω,nearPairMass (X ω) L δ ∂P) =
      ∫⁻ u in Ioo (-δ) δ, ENNReal.ofReal (vOverlap (u/L)) ∂factorialPairReduced P X := by
  let K (ω : Ω) := (X ω).sampleAnchor 1 false
  have hK : Measurable K := (Config.measurable_sampleAnchor _ _).comp hX
  letI := tupleAnchorLaw_finiteOnCompacts hX 1 false hm
  letI : IsFiniteMeasureOnCompacts (factorialReduced P X 1) := finiteOnCompacts_unitSlice _
  let F (u : ℝ) := (Ioo (-δ) δ).indicator (fun x => ENNReal.ofReal (vOverlap (x/L))) u
  have hF : Measurable F := (ENNReal.measurable_ofReal.comp (continuous_vOverlap.comp (continuous_id.div_const _)).measurable).indicator measurableSet_Ioo
  have hr (u : Coordinates 1) :
      (∫⁻ x, nearKernel L δ (x,u)) = ENNReal.ofReal L*F (u 0) := by
    by_cases h : |u 0|<δ
    · simp only [nearKernel,h,if_true,scaled_overlap hL,F,indicator_of_mem (show u 0∈Ioo (-δ) δ from abs_lt.mp h),ENNReal.ofReal_mul hL.le]
    · simp only [nearKernel,h,if_false,lintegral_zero,F,indicator_of_notMem (show u 0∉Ioo (-δ) δ from mt abs_lt.mpr h),mul_zero]
  rw [←lintegral_indicator measurableSet_Ioo]
  change (∫⁻ ω, ENNReal.ofReal (1/L)*(∫⁻ z,nearKernel L δ z ∂K ω) ∂P) = ∫⁻ u,F u ∂factorialPairReduced P X
  have mA : Measurable (fun ω => ∫⁻ z,nearKernel L δ z ∂K ω) := (Measure.measurable_lintegral (measurable_nearKernel L δ)).comp hK
  rw [lintegral_const_mul _ mA,
    ←Measure.lintegral_bind hK.aemeasurable (measurable_nearKernel _ _).aemeasurable]
  change ENNReal.ofReal (1/L)*(∫⁻ z,nearKernel L δ z ∂factorialAnchorLaw P X 1)=_
  rw [factorialAnchorLaw_eq_prod hX hs 1 hm,lintegral_prod_symm _ (measurable_nearKernel _ _).aemeasurable]
  simp only [hr]
  have mh : Measurable (fun y : Coordinates 1 => F (y 0)) := hF.comp (measurable_pi_apply 0)
  rw [lintegral_const_mul _ mh,←mul_assoc,←ENNReal.ofReal_mul (by positivity),one_div_mul_cancel hL.ne',ENNReal.ofReal_one,one_mul,
    factorialPairReduced,lintegral_map hF (measurable_pi_apply 0)]

theorem nearPairMass_lower [IsProbabilityMeasure P] (hX : Measurable X) (hs : Stationary P X)
    (hm : LocalMoment P X 2) (hc : UnitCellL4 P X) {L δ : ℝ} (hL : 0<L) (hδ : 0≤δ) (hd : δ≤1) :
    (factorialPairReduced P X).real (Ioo (-δ) δ) ≤
      (∫⁻ ω,nearPairMass (X ω) L δ ∂P).toReal+200*δ/L := by
  let μ := factorialPairReduced P X
  let N := Ioo (-δ) δ
  let ofn (u : ℝ) := ENNReal.ofReal (vOverlap (u/L))
  have ho : Measurable ofn := ENNReal.measurable_ofReal.comp (continuous_vOverlap.comp (continuous_id.div_const _)).measurable
  have hmass : μ.real N≤100 := (Cutoffs.appendix_qJ (γ:=1/2) hX hc (by norm_num) (by norm_num) hd).1
  have hμ : μ N ≠ ∞ := by
    have hle : μ ≤ reducedPairMeasure P X := by rw [reducedPairMeasure_diagonal hX];exact Measure.le_add_right le_rfl
    letI := finiteOnCompacts_reducedPairMeasure hX hm
    exact ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne ((hle N).trans (measure_mono Ioo_subset_Icc_self))
  have hq : (∫⁻ u in N,ofn u ∂μ)≤μ N := by
    calc
      _ ≤ ∫⁻ _ in N,(1:ℝ≥0∞) ∂μ := by
        apply lintegral_mono;intro u
        exact (ENNReal.ofReal_le_ofReal (v_correlation_bounds _).2.1).trans_eq (by simp)
      _ = _ := by simp
  have H : μ N≤(∫⁻ u in N,ofn u ∂μ)+ENNReal.ofReal (2*δ/L)*μ N := by
    rw [←setLIntegral_const,←lintegral_add_left ho]
    calc
      _ = ∫⁻ _ in N,(1:ℝ≥0∞) ∂μ := by simp
      _ ≤ _ := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro u hu
        have h := (abs_le.mp (v_correlation_bounds (u/L)).2.2).2
        have hp := (abs_lt.mpr hu).le
        have hreal : 1≤vOverlap (u/L)+2*δ/L := by
          dsimp only [vOverlap]
          rw [abs_div,abs_of_pos hL] at h
          rw [mul_div_assoc]
          linarith only [h,mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp hL.le) (by norm_num : 0≤(2:ℝ))]
        simpa only [ENNReal.ofReal_one,ofn] using! (ENNReal.ofReal_le_ofReal hreal).trans ENNReal.ofReal_add_le
  rw [nearPairMass_mean hX hs hm hL]
  have H' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ne_top_of_le_ne_top hμ hq,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ⟩) H
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hμ hq) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at H'
  have hc' := mul_le_mul_of_nonneg_left hmass (by positivity : 0≤2*δ/L)
  change (μ N).toReal ≤ _ at H' ⊢
  change (2*δ/L)*(μ N).toReal ≤ _ at hc'
  change (μ N).toReal ≤ (∫⁻ u in N,ofn u ∂μ).toReal + 200*δ/L
  rw [show 200*δ/L=(2*δ/L)*100 by ring]
  linarith

#print axioms scaled_overlap
#print axioms nearPairMass_mean
#print axioms nearPairMass_lower
end Work2.W8
