module

public import Work2.W8RobustBadCell

@[expose] public section

/-! The signed triple-test margin controls its positive mass. Only the
two differences to the anchor need to be snapped. The defective alternatives
are exchanged by swapping the two partner labels. -/
noncomputable section
open MeasureTheory Set Classical
open scoped ENNReal
namespace Work2.W8
open Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω→Config}

private def F (z : Coordinates 2) := tripleS (z 0) (z 1)
private theorem mF : Measurable F := by
  unfold F tripleS
  exact ((continuous_sineKernel.measurable.comp (measurable_pi_apply 0)).mul (continuous_sineKernel.measurable.comp (measurable_pi_apply 1))).mul (continuous_sineKernel.measurable.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1)))

private theorem weighted_cell_cover (μ : Measure (Coordinates 2)) (A : ℝ≥0∞)
    (hμ : ∀ p, μ (gapCell p)≤A) :
    (∫⁻ z, ENNReal.ofReal |F z| ∂μ) ≤ 27*24*A := by
  apply (lintegral_grid_cover μ _ (fun p => 27*ENNReal.ofReal (gridTriple p)) ?_).trans
  · calc
      _ ≤ ∑' p, (27*ENNReal.ofReal (gridTriple p))*A :=
        ENNReal.tsum_le_tsum fun p => mul_le_mul_right (hμ p) _
      _ = 27*(∑' p,ENNReal.ofReal (gridTriple p))*A := by rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
      _ ≤ _ := by gcongr; exact gridTriple_total
  · intro p z hz
    rw [show (27:ℝ≥0∞)=ENNReal.ofReal 27 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal ((triple_cell_envelope p.1 p.2 hz.1 hz.2).trans_eq (by unfold gridTriple;ring))

theorem integrable_tripleS_reduced (hX : Measurable X) (hc : UnitCellL4 P X) :
    Integrable (fun z : Coordinates 2 => tripleS (z 0) (z 1)) (factorialReduced P X 2) := by
  refine ⟨mF.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  change (∫⁻ z, ENNReal.ofReal ‖F z‖ ∂factorialReduced P X 2)<∞
  simp only [Real.norm_eq_abs]
  exact (weighted_cell_cover _ 500 (fun p => triple_cell_mass hX hc p.1 p.2)).trans_lt (by norm_num)

/-- The third factorial signed margin bounds its positive part. D is the
actual defective reduced-pair mass, with exactly the manuscript's cutoff. -/
theorem positive_triple_bound (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 3)
    (hc : UnitCellL4 P X) {M δ h₀ : ℝ} (hM : 12≤M) (hd : δ≤1/16) (hp : 0≤δ)
    (hsig : |∫ z : Coordinates 2, tripleS (z 0) (z 1) ∂factorialReduced P X 2|≤h₀) :
    (∫⁻ z, ENNReal.ofReal (tripleS (z 0) (z 1)) ∂factorialReduced P X 2).toReal ≤
      4000000*(δ+Real.sqrt ((factorialPairReduced P X).real (defectSet M δ))+(2+Real.log M)/M)+h₀ := by
  let μ := factorialReduced P X 2
  let D := defectSet M δ
  let d := factorialPairReduced P X D
  let K := symmetricRegion M
  let G := {z : Coordinates 2 | closeHalf δ (z 0) ∧ closeHalf δ (z 1)}
  let T (i:Fin 2) := (fun z : Coordinates 2 => z i) ⁻¹' D
  have mD := measurable_defectSet M δ
  have mt (i : Fin 2) : MeasurableSet (T i) := (measurable_pi_apply i) mD
  have mg : MeasurableSet G := by
    have m (i:Fin 2) : Measurable (fun z : Coordinates 2 => z i) := measurable_pi_apply i
    exact (m 0 (measurable_closeHalf δ)).inter (m 1 (measurable_closeHalf δ))
  have mk : MeasurableSet K := by
    have c0 : Continuous (fun z : Coordinates 2 => |z 0|) := by fun_prop
    have c1 : Continuous (fun z : Coordinates 2 => |z 1|) := by fun_prop
    have c2 : Continuous (fun z : Coordinates 2 => |z 0-z 1|) := by fun_prop
    exact (measurableSet_le c0.measurable measurable_const).inter ((measurableSet_le c1.measurable measurable_const).inter (measurableSet_le c2.measurable measurable_const))
  have mneg : Measurable negativeTriple := ENNReal.measurable_ofReal.comp mF.neg
  have hD : (∫⁻ z in T 0, negativeTriple z ∂μ) ≤ 27*24*(d^(1/2:ℝ)*71) := by
    apply (lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (neg_le_abs (F z)))).trans
    apply weighted_cell_cover
    intro p
    rw [Measure.restrict_apply (gapCell_meas p)]
    exact defective_cell_mass hX hc p D mD
  let swap (z : Coordinates 2) := ![z 1,z 0]
  have ms : Measurable swap := by
    apply measurable_pi_lambda; intro i; fin_cases i
    · exact measurable_pi_apply 1
    · exact measurable_pi_apply 0
  have Hswap := factorialReduced_triple_swap hX hs hm
  change μ.map swap=μ at Hswap
  have hswap : (∫⁻ z in T 1, negativeTriple z ∂μ) = ∫⁻ z in T 0, negativeTriple z ∂μ := by
    rw [←lintegral_indicator (mt 1),←lintegral_indicator (mt 0)]
    conv_rhs => rw [←Hswap,lintegral_map (mneg.indicator (mt 0)) ms]
    apply lintegral_congr; intro z
    have he : swap z ∈ T 0 ↔ z ∈ T 1 := Iff.rfl
    by_cases hz : z ∈ T 1
    · rw [indicator_of_mem hz,indicator_of_mem (he.mpr hz)]
      change ENNReal.ofReal (-(tripleS (z 0) (z 1)))=ENNReal.ofReal (-(tripleS (z 1) (z 0)))
      unfold tripleS; rw [←neg_sub (z 0) (z 1),sineKernel_neg,mul_comm (sineKernel (z 1))]
    · simp only [indicator_of_notMem hz,indicator_of_notMem (fun h => hz (he.mp h))]
  have hpoint (z : Coordinates 2) : negativeTriple z ≤ Kᶜ.indicator negativeTriple z + G.indicator negativeTriple z +
      (T 0).indicator negativeTriple z + (T 1).indicator negativeTriple z := by
    by_cases hk : z∈K
    · by_cases hg : z∈G
      · rw [indicator_of_mem hg]; exact le_add_right (le_add_right (le_add_left le_rfl))
      · have h00 : z∈T 0 ∨ z∈T 1 := by
          change ¬(closeHalf δ (z 0) ∧ closeHalf δ (z 1)) at hg
          by_cases hi : closeHalf δ (z 0)
          · exact Or.inr ⟨fun hj => hg ⟨hi,hj⟩,abs_le.mp hk.2.1⟩
          · exact Or.inl ⟨hi,abs_le.mp hk.1⟩
        rcases h00 with he|he
        · rw [indicator_of_mem he]; exact le_add_right (le_add_left le_rfl)
        · rw [indicator_of_mem he]; exact le_add_left le_rfl
    · rw [indicator_of_mem (show z∈Kᶜ from hk)]; exact le_add_right (le_add_right (le_add_right le_rfl))
  have hmain := lintegral_mono (μ:=μ) hpoint
  have m2 : Measurable (fun z => Kᶜ.indicator negativeTriple z + G.indicator negativeTriple z) :=
    (mneg.indicator mk.compl).add (mneg.indicator mg)
  have m3 : Measurable (fun z => Kᶜ.indicator negativeTriple z + G.indicator negativeTriple z +
      (T 0).indicator negativeTriple z) := m2.add (mneg.indicator (mt 0))
  rw [lintegral_add_left m3 _, lintegral_add_left m2 _, lintegral_add_left (mneg.indicator mk.compl) _,
    lintegral_indicator (mt 0),lintegral_indicator (mt 1),lintegral_indicator mk.compl,lintegral_indicator mg,hswap] at hmain
  have hneg := hmain.trans (add_le_add (add_le_add (add_le_add (far_negative_mass hX hc hM) (good_negative_mass hX hc hp hd)) hD) hD)
  letI := tupleAnchorLaw_finiteOnCompacts hX 2 false hm
  have hm2 := hm.lower hX (by decide : 2≤3)
  letI := tupleAnchorLaw_finiteOnCompacts hX 1 false hm2
  letI := finiteOnCompacts_factorialPairReduced hX hm2
  have hdtop : d ≠ ∞ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (inter_subset_right (s:={u | ¬closeHalf δ u})))
  have hdr : d^(1/2:ℝ)≠∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hdtop
  have hterm : 27*24*(d^(1/2:ℝ)*71)≠∞ := ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hdr (by norm_num))
  have hlog := Real.log_nonneg (by linarith : 1≤M)
  have hT : (∫⁻ z,negativeTriple z ∂μ).toReal ≤ 1350000*(2+Real.log M)/M+2700000*δ+2*(27*24*(Real.sqrt d.toReal*71)) := by
    apply (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩,hterm⟩,hterm⟩) hneg).trans_eq
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩,hterm⟩) hterm, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) hterm, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal (by positivity : 0≤1350000*(2+Real.log M)/M),ENNReal.toReal_ofReal (by positivity : 0≤2700000*δ),
      ENNReal.toReal_mul,←ENNReal.toReal_rpow,←Real.sqrt_eq_rpow]
    norm_num;ring
  have hi := integrable_tripleS_reduced hX hc
  have hidentity := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
  change (∫ z, F z ∂μ) = (∫⁻ z, ENNReal.ofReal (F z) ∂μ).toReal-(∫⁻ z,negativeTriple z ∂μ).toReal at hidentity
  have hpos := (le_abs_self _).trans hsig
  change (∫ z,F z ∂μ)≤h₀ at hpos
  change (∫⁻ z, ENNReal.ofReal (F z) ∂μ).toReal ≤ 4000000*(δ+Real.sqrt d.toReal+(2+Real.log M)/M)+h₀
  rw [show 1350000*(2+Real.log M)/M=1350000*((2+Real.log M)/M) by ring] at hT
  have hZ : 0 ≤ (2+Real.log M)/M := div_nonneg (by linarith) (by linarith)
  generalize (2+Real.log M)/M = Z at hT hZ ⊢
  linarith only [hidentity,hpos,hT,hZ,hp,Real.sqrt_nonneg d.toReal]

#print axioms integrable_tripleS_reduced
#print axioms positive_triple_bound
end Work2.W8
