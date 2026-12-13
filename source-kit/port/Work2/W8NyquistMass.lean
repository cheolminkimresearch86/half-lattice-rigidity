module

public import Work2.W8Nyquist
public import Work2.W8NyquistCells
public import Work2.W8CellBounds
public import Work2.W8RobustWindow
public import Work2.W8AnchorIntensity

@[expose] public section

/-! The full positive-frequency mass estimate (qPhi), from the actual
near and defective factorial-pair counts of the process. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Work2.W8
open Model Cutoffs

def defectSet (M δ : ℝ) : Set ℝ := {u | ¬closeHalf δ u} ∩ Icc (-M) M

theorem measurable_defectSet (M δ : ℝ) : MeasurableSet (defectSet M δ) :=
  (measurable_closeHalf δ).compl.inter measurableSet_Icc

private theorem min_le_majorant {γ : ℝ} (hγ : 0<γ) (u : ℝ) :
    min 1 (|γ*u|^2)⁻¹ ≤ 2*rationalMajorant γ⁻¹ u := by
  unfold rationalMajorant
  rw [div_inv_eq_mul,sq_abs,mul_comm u γ,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  by_cases h : (γ*u)^2≤1
  · apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
    linarith
  · have hp : 0<(γ*u)^2 := by linarith
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
    rw [inv_mul_eq_div,div_le_iff₀ hp]
    linarith

private theorem tail_le_majorant {γ M u : ℝ} (hγ : 0<γ) (hM : 0<M) (hu : M < |u|) :
    (γ^2*|u|^3)⁻¹ ≤ (2/(γ^2*M^3))*rationalMajorant M u := by
  have hau : 0 < |u| := hM.trans hu
  have hh : (γ^2*|u|^3)⁻¹ ≤ (2/(γ^2*M^3))*((1+(|u|/M)^2)⁻¹) := by
    rw [←one_div,←one_div,div_mul_div_comm]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul, mul_one,div_pow]
    field_simp [hM.ne']
    have hp : M^3+M*|u|^2≤2*|u|^3 := by
      nlinarith only [pow_le_pow_left₀ hM.le hu.le 3,mul_le_mul_of_nonneg_right hu.le (sq_nonneg |u|)]
    linarith only [hp]
  simpa only [rationalMajorant,div_pow,sq_abs] using! hh

private def nyquistEnvelope (M γ δ : ℝ) (u : ℝ) : ℝ :=
  2*(Ioo (-δ) δ).indicator 1 u + 2*(defectSet M δ).indicator 1 u +
    (10*δ)*rationalMajorant γ⁻¹ u + (2/(γ^2*M^3))*rationalMajorant M u

private theorem nyquistEnvelope_bound {M γ δ : ℝ} (hM : 0<M) (hγ : 0<γ)
    (hδ : 0<δ) (hd : δ≤1/16) (u : ℝ) :
    ‖nyquistTest γ hγ u‖ ≤ nyquistEnvelope M γ δ u := by
  classical
  have h1 : 0 ≤ (Ioo (-δ) δ).indicator (1:ℝ→ℝ) u := indicator_nonneg (fun _ _ => zero_le_one) _
  have h2 : 0 ≤ (defectSet M δ).indicator (1:ℝ→ℝ) u := indicator_nonneg (fun _ _ => zero_le_one) _
  have h3 := mul_nonneg (by positivity : 0≤10*δ) (majorant_nonneg γ⁻¹ u)
  have h4 := mul_nonneg (by positivity : 0≤2/(γ^2*M^3)) (majorant_nonneg M u)
  unfold nyquistEnvelope
  by_cases hn : u∈Ioo (-δ) δ
  · rw [indicator_of_mem hn,Pi.one_apply];linarith [nyquistTest_norm hγ u]
  by_cases ht : M < |u|
  · have hne := abs_pos.mp (hM.trans ht)
    linarith [(nyquistTest_tail (γ:=γ) (u:=u) hγ hne).trans (tail_le_majorant hγ hM ht)]
  by_cases h : closeHalf δ u
  · obtain ⟨k,hk⟩ := h
    have hk' : k≠0 := by rintro rfl;simp only [Int.cast_zero,zero_div,sub_zero] at hk;exact hn (abs_lt.mp hk)
    have hb := (nyquistTest_near_half hγ hd hk' hk).trans
      (mul_le_mul_of_nonneg_left (min_le_majorant hγ u) (by positivity))
    linarith
  · have hu : u∈defectSet M δ := ⟨h,abs_le.mp (le_of_not_gt ht)⟩
    rw [indicator_of_mem hu,Pi.one_apply];linarith [nyquistTest_norm hγ u]

theorem qPhi_raw {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    (hu : ∀ j : ℤ, μ (Ico (j:ℝ) (j+1)) ≤ 50) {M γ δ : ℝ}
    (hM : 1≤M) (hγ : 0<γ) (hγ' : γ≤1) (hδ : 0<δ) (hd : δ≤1/16) :
    Integrable (nyquistTest γ hγ) μ ∧ pairing μ (nyquistWeight γ hγ) ≤
      2*μ.real (Ioo (-δ) δ) + 2*μ.real (defectSet M δ) + 10^5*δ/γ + 10^4*(γ*M)^(-2:ℤ) := by
  have hMp : 0<M := by linarith
  have hu' (j : ℤ) : μ (Ico (j:ℝ) (j+1)) ≤ ENNReal.ofReal 50 := by simpa using! hu j
  have ha := majorant_measure (μ:=μ) (c:=50) (s:=γ⁻¹) (by norm_num) (one_le_inv₀ hγ |>.mpr hγ') hu'
  have hb := majorant_measure (μ:=μ) (c:=50) (s:=M) (by norm_num) hM hu'
  have hnear : μ (Ioo (-δ) δ) ≠ ∞ := ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono Ioo_subset_Icc_self)
  have hdef : μ (defectSet M δ) ≠ ∞ := ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono inter_subset_right)
  have hN : Integrable ((Ioo (-δ) δ).indicator (1:ℝ→ℝ)) μ := (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const hnear.lt_top.ne)
  have hD : Integrable ((defectSet M δ).indicator (1:ℝ→ℝ)) μ := (integrable_indicator_iff (measurable_defectSet M δ)).mpr (integrableOn_const hdef.lt_top.ne)
  have hG : Integrable (nyquistEnvelope M γ δ) μ := (((hN.const_mul 2).add (hD.const_mul 2)).add (ha.1.const_mul _)).add (hb.1.const_mul _)
  have hm : Continuous (nyquistTest γ hγ) := continuous_inverseWeight (window_integrable _ _)
  have htest := hG.mono' hm.aestronglyMeasurable (ae_of_all μ (nyquistEnvelope_bound hMp hγ hδ hd))
  refine ⟨htest,?_⟩
  have hp : pairing μ (nyquistWeight γ hγ) ≤ ∫ u,nyquistEnvelope M γ δ u ∂μ :=
    (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans (integral_mono htest.norm hG (nyquistEnvelope_bound hMp hγ hδ hd)))
  have hg : (∫ u,nyquistEnvelope M γ δ u ∂μ) =
      2*μ.real (Ioo (-δ) δ)+2*μ.real (defectSet M δ) +
      10*δ*(∫ u, rationalMajorant γ⁻¹ u ∂μ)+(2/(γ^2*M^3))*(∫ u,rationalMajorant M u ∂μ) := by
    unfold nyquistEnvelope
    rw [integral_add (f:=fun u => 2*_+2*_+10*δ*_) (((hN.const_mul 2).add (hD.const_mul 2)).add (ha.1.const_mul _)) (hb.1.const_mul _),
      integral_add (f:=fun u => 2*_+2*_) ((hN.const_mul 2).add (hD.const_mul 2)) (ha.1.const_mul _),
      integral_add (hN.const_mul 2) (hD.const_mul 2)]
    simp only [integral_const_mul,integral_indicator_one measurableSet_Ioo,integral_indicator_one (measurable_defectSet M δ)]
  rw [hg] at hp
  have h1 := mul_le_mul_of_nonneg_left ha.2 (by positivity : 0≤10*δ)
  have h2 := mul_le_mul_of_nonneg_left hb.2 (by positivity : 0≤2/(γ^2*M^3))
  have hπ : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
  have h3 := mul_le_mul_of_nonneg_left hπ (by positivity : 0≤10*δ*(4*50*γ⁻¹))
  have h4 := mul_le_mul_of_nonneg_left hπ (by positivity : 0≤2/(γ^2*M^3)*(4*50*M))
  have h5 : 2/(γ^2*M^3)*(4*50*M)*4 = 1600*(γ*M)^(-2:ℤ) := by
    rw [show (-2:ℤ) = -(2:ℕ) by decide,zpow_neg,zpow_natCast];field_simp [hγ.ne',hMp.ne'] <;> ring
  have h6 : 10*δ*(4*50*γ⁻¹)*4 = 8000*δ/γ := by rw [div_eq_mul_inv];ring
  rw [h5] at h4;rw [h6] at h3
  have h7 : 0≤(γ*M)^(-2:ℤ) := by positivity
  have h8 : 0≤δ/γ := by positivity
  rw [←mul_assoc (10*δ) _ Real.pi] at h1
  rw [←mul_assoc (2/(γ^2*M^3)) _ Real.pi] at h2
  have hb1 := h1.trans h3
  have hb2 := h2.trans h4
  rw [mul_div_assoc] at hb1
  rw [mul_div_assoc]
  linarith only [hp,hb1,hb2,h7,h8]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Config}

theorem qPhi (hX : Measurable X) (hm : LocalMoment P X 2) (hcell : UnitCellL4 P X)
    {M γ δ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hγ' : γ≤1) (hδ : 0<δ) (hd : δ≤1/16) :
    pairing (reducedPairMeasure P X) (nyquistWeight γ hγ) ≤
      2*(processIntensity P X).toReal+2*(factorialPairReduced P X).real (Ioo (-δ) δ) +
      10^5*δ/γ+2*(factorialPairReduced P X).real (defectSet M δ)+10^4*(γ*M)^(-2:ℤ) := by
  letI := finiteOnCompacts_reducedPairMeasure hX hm
  have H := (qPhi_raw (μ:=reducedPairMeasure P X) (fun j => raw_cell_mass hX hcell j) hM hγ hγ' hδ hd).2
  have hlam := processIntensity_ne_top (hm.lower hX (by decide : 1≤2))
  have hzero : (0:ℝ)∈Ioo (-δ) δ := ⟨by linarith,hδ⟩
  have hnot : (0:ℝ)∉defectSet M δ := fun h => h.1 ⟨0,by simpa using! hδ⟩
  have hκ : factorialPairReduced P X ≤ reducedPairMeasure P X := by
    rw [reducedPairMeasure_diagonal hX];exact Measure.le_add_right le_rfl
  have hne : factorialPairReduced P X (Ioo (-δ) δ)≠∞ :=
    ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne ((hκ _).trans (measure_mono Ioo_subset_Icc_self))
  have hn : (reducedPairMeasure P X).real (Ioo (-δ) δ) =
      (factorialPairReduced P X).real (Ioo (-δ) δ)+(processIntensity P X).toReal := by
    simp [measureReal_def,reducedPairMeasure_diagonal hX,Measure.add_apply,Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Ioo,hzero,ENNReal.toReal_add hne hlam]
  have hD : (reducedPairMeasure P X).real (defectSet M δ) =
      (factorialPairReduced P X).real (defectSet M δ) := by
    simp [measureReal_def,reducedPairMeasure_diagonal hX,Measure.add_apply,Measure.smul_apply,
      Measure.dirac_apply' _ (measurable_defectSet M δ),hnot]
  rw [hn,hD] at H
  linarith

#print axioms qPhi
#print axioms qPhi_raw
end Work2.W8
