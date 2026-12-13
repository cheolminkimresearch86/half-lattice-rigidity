module

public import Work2.W8RobustNegative
public import Work2.W8NyquistMass
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

/-! A defective pair can be retained while dropping the distinctness and
gap restrictions on its third label. The per-cell defective triple mass
is bounded using exactly four local count factors. -/
noncomputable section
open MeasureTheory Set Classical
open scoped ENNReal
namespace Work2.W8
open Model

private def Btest (i : ℤ) (D : Set ℝ) : Set (ℝ×Coordinates 1) :=
  Ico 0 1 ×ˢ ((fun z : Coordinates 1 => z 0) ⁻¹' (D ∩ Ico (i:ℝ) (i+1)))
private def Bcount (C : Config) (i : ℤ) (D : Set ℝ) := C.sampleAnchor 1 false (Btest i D)
private theorem mBtest (i : ℤ) {D : Set ℝ} (mD : MeasurableSet D) : MeasurableSet (Btest i D) :=
  measurableSet_Ico.prod ((measurable_pi_apply 0) (mD.inter measurableSet_Ico))

def restrictedCell (p : ℤ×ℤ) (D : Set ℝ) : Set (Coordinates 2) :=
  gapCell p ∩ ((fun z : Coordinates 2 => z 0) ⁻¹' D)
private theorem mRestrictedCell p {D : Set ℝ} (mD : MeasurableSet D) : MeasurableSet (restrictedCell p D) :=
  (gapCell_meas p).inter ((measurable_pi_apply 0) mD)

private theorem Bcount_le (C : Config) (i : ℤ) (D : Set ℝ) (mD : MeasurableSet D) :
    Bcount C i D ≤ C.count (Ico 0 1)*C.count (Ico (i:ℝ) (i+2)) := by
  let A : Fin 2→Set ℝ := ![Ico 0 1,Ico (i:ℝ) (i+2)]
  have h := sampleAnchor_le_rect C 1 false (mBtest i mD) A (by
    intro x hx j
    change x 0 ∈ Ico 0 1 ∧ x 1-x 0 ∈ D ∩ Ico (i:ℝ) (i+1) at hx
    fin_cases j
    · exact hx.1
    · change x 1 ∈ Ico (i:ℝ) (i+2)
      exact ⟨by linarith [hx.1.1,hx.2.2.1],by linarith [hx.1.2,hx.2.2.2]⟩)
  simpa [Bcount,A,Fin.prod_univ_two] using! h

private theorem dominated_triples (C : Config) (p : ℤ×ℤ) (D : Set ℝ) (mD : MeasurableSet D) :
    C.sampleAnchor 2 false (Ico 0 1 ×ˢ restrictedCell p D) ≤
      Bcount C p.1 D * C.count (Ico (p.2:ℝ) (p.2+2)) := by
  let pair (t : Fin 3 ↪ C.Label) : Fin 2 ↪ C.Label := (Fin.castLEEmb (by decide : 2≤3)).trans t
  let project (t : Fin 3 ↪ C.Label) := (pair t,t 2)
  have inj : Function.Injective project := by
    intro t v h
    apply Function.Embedding.ext; intro j; fin_cases j
    · exact congrArg (fun q : (Fin 2 ↪ C.Label)×C.Label => q.1 0) h
    · exact congrArg (fun q : (Fin 2 ↪ C.Label)×C.Label => q.1 1) h
    · exact congrArg Prod.snd h
  let F (q : Fin 2 ↪ C.Label) : ℝ≥0∞ := (Btest p.1 D).indicator 1 (anchorChart (fun j => (q j).1))
  let V (l : C.Label) := (Ico (p.2:ℝ) (p.2+2)).indicator (fun _ => (1:ℝ≥0∞)) l.1
  let R := Ico (0:ℝ) 1 ×ˢ restrictedCell p D
  rw [Bcount,Config.sampleAnchor_apply _ _ _ (measurableSet_Ico.prod (mRestrictedCell _ mD)),
    Config.sampleAnchor_apply _ _ _ (mBtest p.1 mD),Config.count_eq_labelSum]
  simp only [Bool.false_eq_true,↓reduceIte]
  change (∑' t : Fin 3 ↪ C.Label,R.indicator 1 (anchorChart (fun i=>(t i).1))) ≤ (∑' q,F q)*(∑' l,V l)
  calc
    _ ≤ ∑' t : Fin 3 ↪ C.Label,F (pair t)*V (t 2) := by
      apply ENNReal.tsum_le_tsum; intro t
      by_cases h : anchorChart (fun j=>(t j).1) ∈ R
      · have hf : F (pair t)=1 := by
          apply indicator_of_mem
          exact ⟨h.1,h.2.2,h.2.1.1⟩
        have hv : V (t 2)=1 := by
          apply indicator_of_mem
          change (t 0).1 ∈ Ico 0 1 ∧ ((_ ∈ _) ∧ (t 2).1-(t 0).1 ∈ Ico (p.2:ℝ) (p.2+1)) ∧ _ at h
          exact ⟨by linarith [h.1.1,h.2.1.2.1],by linarith [h.1.2,h.2.1.2.2]⟩
        simp [h,hf,hv]
      · simp [h]
    _ ≤ ∑' q : (Fin 2 ↪ C.Label)×C.Label,F q.1*V q.2 :=
      ENNReal.tsum_comp_le_tsum_of_injective inj (fun q => F q.1*V q.2)
    _ = _ := by rw [ENNReal.tsum_prod']; simp_rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]

private theorem mixed_holder {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {B V : Ω→ℝ≥0∞}
    (mB : Measurable B) (mV : Measurable V) :
    (∫⁻ ω,B ω*V ω ∂P) ≤ (∫⁻ ω,B ω ∂P)^(1/2:ℝ)*(∫⁻ ω,B ω*(V ω)^2 ∂P)^(1/2:ℝ) := by
  let f ω := B ω^(1/2:ℝ)
  let g ω := f ω * V ω
  have mf : Measurable f := mB.pow_const _
  have mg : Measurable g := mf.mul mV
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two mf.aemeasurable mg.aemeasurable
  have hf (ω : Ω) : f ω^2=B ω := by
    dsimp only [f]; rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul];norm_num
  have he (ω : Ω) : (f*g) ω = B ω*V ω := by change f ω*(f ω*V ω) = _; rw [←mul_assoc,←sq,hf]
  change _ ≤ (∫⁻ ω, f ω ^ (2:ℝ) ∂P) ^ (1/2:ℝ) * (∫⁻ ω,g ω ^ (2:ℝ) ∂P) ^ (1/2:ℝ) at h
  simpa only [he,ENNReal.rpow_ofNat,g,mul_pow,hf] using! h

private theorem fourth_count_product {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω→Config}
    (hX : Measurable X) (hc : UnitCellL4 P X) (i j : ℤ) :
    (∫⁻ ω, (X ω).count (Ico 0 1)*(X ω).count (Ico (i:ℝ) (i+2))*((X ω).count (Ico (j:ℝ) (j+2)))^2 ∂P) ≤ 5000 := by
  let A (ω : Ω) := (X ω).realCount (Ico 0 1)
  let U (ω : Ω) := (X ω).realCount (Ico (i:ℝ) (i+2))
  let V (ω : Ω) := (X ω).realCount (Ico (j:ℝ) (j+2))
  have hE (a b : ℝ) (ω : Ω) : ‖(X ω).realCount (Ico a b)‖ₑ=(X ω).count (Ico a b) := by
    rw [Config.realCount,←ofReal_norm_eq_enorm,Real.norm_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal]
    rw [←Config.countingMeasure_apply _ measurableSet_Ico]; exact measure_Ico_lt_top.ne
  have mA : AEStronglyMeasurable A P := ((Config.measurable_realCount measurableSet_Ico).comp hX).aestronglyMeasurable
  have mU : AEStronglyMeasurable U P := ((Config.measurable_realCount measurableSet_Ico).comp hX).aestronglyMeasurable
  have mV : AEStronglyMeasurable V P := ((Config.measurable_realCount measurableSet_Ico).comp hX).aestronglyMeasurable
  have ht : (∫⁻ ω, (X ω).count (Ico 0 1)*(X ω).count (Ico (i:ℝ) (i+2))*((X ω).count (Ico (j:ℝ) (j+2)))^2 ∂P) = eLpNorm ((A*U)*(V*V)) 1 P := by
    rw [eLpNorm_one_eq_lintegral_eNorm ((mA.mul mU).mul (mV.mul mV))]; simp [A,U,V,Pi.mul_apply,enorm_mul,hE,sq]
  rw [ht]
  have eA : eLpNorm A 4 P ≤ 5 := by simpa [A] using! hc 0
  haveI : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_add]⟩
  have eAU : eLpNorm (A*U) 2 P ≤ 50 := (eLpNorm_smul_le_mul_eLpNorm (p:=4) (q:=4) (r:=2) mA mU).trans
    ((mul_le_mul' eA (cellL4_two hX hc i)).trans (by norm_num))
  have eVV : eLpNorm (V*V) 2 P ≤ 100 := (eLpNorm_smul_le_mul_eLpNorm (p:=4) (q:=4) (r:=2) mV mV).trans
    ((mul_le_mul' (cellL4_two hX hc j) (cellL4_two hX hc j)).trans (by norm_num))
  exact (eLpNorm_smul_le_mul_eLpNorm (p:=2) (q:=2) (r:=1) (mA.mul mU) (mV.mul mV)).trans
    ((mul_le_mul' eAU eVV).trans (by norm_num))

theorem defective_cell_mass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω→Config}
    (hX : Measurable X) (hc : UnitCellL4 P X) (p : ℤ×ℤ) (D : Set ℝ) (mD : MeasurableSet D) :
    factorialReduced P X 2 (restrictedCell p D) ≤ ((factorialPairReduced P X D)^(1/2:ℝ))*71 := by
  let B ω := Bcount (X ω) p.1 D
  let V ω := (X ω).count (Ico (p.2:ℝ) (p.2+2))
  have mb : Measurable B := (Measure.measurable_coe (mBtest p.1 mD)).comp ((Config.measurable_sampleAnchor _ _).comp hX)
  have mv : Measurable V := (Config.measurable_count measurableSet_Ico).comp hX
  have hB : (∫⁻ ω,B ω ∂P) ≤ factorialPairReduced P X D := by
    have he : (∫⁻ ω,B ω ∂P) = factorialPairReduced P X (D ∩ Ico (p.1:ℝ) (p.1+1)) := by
      rw [factorialPairReduced,Measure.map_apply (measurable_pi_apply 0) (mD.inter measurableSet_Ico),
        factorialReduced, unitSlice_apply _ ((measurable_pi_apply 0) (mD.inter measurableSet_Ico)),
        factorialAnchorLaw]
      exact (tupleAnchorLaw_apply hX 1 false (mBtest p.1 mD)).symm
    exact he.trans_le (measure_mono inter_subset_left)
  have h4 : (∫⁻ ω,B ω*(V ω)^2 ∂P) ≤ 5000 := by
    apply (lintegral_mono (fun ω => mul_le_mul_left (Bcount_le (X ω) p.1 D mD) (V ω ^ 2))).trans
    exact fourth_count_product hX hc p.1 p.2
  rw [factorialReduced,unitSlice_apply _ (mRestrictedCell _ mD),factorialAnchorLaw,
    tupleAnchorLaw_apply hX _ _ (measurableSet_Ico.prod (mRestrictedCell _ mD))]
  apply (lintegral_mono (fun ω => dominated_triples (X ω) p D mD)).trans
  apply (mixed_holder P mb mv).trans
  apply mul_le_mul' (ENNReal.rpow_le_rpow hB (by norm_num))
  apply (ENNReal.rpow_le_rpow h4 (by norm_num)).trans
  rw [one_div,ENNReal.rpow_inv_le_iff (by norm_num : 0<(2:ℝ)), ENNReal.rpow_ofNat]
  norm_num

#print axioms defective_cell_mass
end Work2.W8
