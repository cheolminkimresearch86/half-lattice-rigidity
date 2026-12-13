module

public import Work2.W8CellL4
public import Work2.W8WindowTails
public import Work2.W8RobustWitnessCount

@[expose] public section

noncomputable section
open Set MeasureTheory Classical
open scoped ENNReal
namespace Work2.W8
open Model

def windowWeight (L x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (QuantWindows.v (x/L))

theorem windowWeight_meas (L : ℝ) : Measurable (windowWeight L) :=
  ENNReal.measurable_ofReal.comp (QuantWindows.v_continuous.measurable.comp (measurable_id.div_const _))

theorem windowWeight_le_one (L x : ℝ) : windowWeight L x ≤ 1 :=
  (ENNReal.ofReal_le_ofReal (QuantWindows.v_le_one _)).trans (by simp)

def nearKernel (L δ : ℝ) (z : ℝ × Coordinates 1) : ℝ≥0∞ :=
  if |z.2 0|<δ then windowWeight L z.1 * windowWeight L (z.1+z.2 0) else 0

theorem measurable_nearKernel (L δ : ℝ) : Measurable (nearKernel L δ) := by
  have hv := windowWeight_meas L
  exact ((hv.comp measurable_fst).mul (hv.comp (measurable_fst.add ((measurable_pi_apply 0).comp measurable_snd)))).ite
    (measurableSet_lt (continuous_abs.measurable.comp ((measurable_pi_apply 0).comp measurable_snd)) measurable_const) measurable_const

def nearPairMass (C : Config) (L δ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1/L) * ∫⁻ z, nearKernel L δ z ∂C.sampleAnchor 1 false

theorem nearPairMass_meas (L δ : ℝ) : Measurable (fun C : Config => nearPairMass C L δ) :=
  measurable_const.mul ((Measure.measurable_lintegral (measurable_nearKernel L δ)).comp (Config.measurable_sampleAnchor _ _))

private def tripleCell (j : ℤ) := Ico ((j:ℝ)-1) ((j:ℝ)+2)
private def oneCell (j : ℤ) := Ico (j:ℝ) ((j:ℝ)+1)
private def lagBlock (j : ℤ) : Set (ℝ × Coordinates 1) :=
  {z | z.1 ∈ oneCell j ∧ z.1+z.2 0 ∈ tripleCell j}

private theorem lagBlock_meas (j : ℤ) : MeasurableSet (lagBlock j) := by
  let g (z : ℝ × Coordinates 1) := z.1+z.2 0
  have hg : Measurable g := measurable_fst.add ((measurable_pi_apply 0).comp measurable_snd)
  exact (measurable_fst (measurableSet_Ico : MeasurableSet (oneCell j))).inter (hg (measurableSet_Ico : MeasurableSet (tripleCell j)))

private theorem lagBlock_mass (C : Config) (j : ℤ) :
    C.sampleAnchor 1 false (lagBlock j) ≤ C.count (oneCell j)*C.count (tripleCell j) := by
  let A : Fin 2 → Set ℝ := ![oneCell j,tripleCell j]
  have H := sampleAnchor_le_rect C 1 false (lagBlock_meas j) A
  rw [Fin.prod_univ_two] at H
  apply H
  rintro x ⟨ha,hb⟩ i
  change x 0 + (x 1-x 0) ∈ tripleCell j at hb
  fin_cases i
  · exact ha
  · simpa using! hb

private def blockCount (C : Config) (j : ℤ) := C.count (oneCell j)*C.count (tripleCell j)
private theorem blockCount_meas (j : ℤ) : Measurable (fun C : Config => blockCount C j) :=
  (Config.measurable_count measurableSet_Ico).mul (Config.measurable_count measurableSet_Ico)

private theorem nearPairMass_le (C : Config) {L δ : ℝ} (hδ : δ ≤ 1) {B : ℤ → ℝ}
    (hB : ∀ j : ℤ, ∀ x ∈ Ico (j:ℝ) (j+1), QuantWindows.v (x/L) ≤ B j) :
    nearPairMass C L δ ≤ ENNReal.ofReal (1/L) * ∑' j, ENNReal.ofReal (B j)*blockCount C j := by
  apply mul_le_mul_right
  calc
    _ ≤ ∫⁻ z, ∑' j, ENNReal.ofReal (B j) * (lagBlock j).indicator (fun _ => (1:ℝ≥0∞)) z ∂C.sampleAnchor 1 false := by
      apply lintegral_mono
      intro z
      let j := ⌊z.1⌋
      have hx : z.1 ∈ oneCell j := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
      by_cases hz : |z.2 0| < δ
      · have hy : z.1+z.2 0 ∈ tripleCell j := by
          exact ⟨by linarith [hx.1,(abs_lt.mp hz).1],by linarith [hx.2,(abs_lt.mp hz).2]⟩
        have H := ENNReal.le_tsum j (f := fun j => ENNReal.ofReal (B j) * (lagBlock j).indicator (fun _ => (1:ℝ≥0∞)) z)
        rw [Set.indicator_of_mem (show z ∈ lagBlock j from ⟨hx,hy⟩),mul_one] at H
        exact (show nearKernel L δ z ≤ windowWeight L z.1 by
          rw [nearKernel,if_pos hz]; exact mul_le_of_le_one_right' (windowWeight_le_one _ _)).trans
          ((ENNReal.ofReal_le_ofReal (hB j _ hx)).trans H)
      · simp [nearKernel,hz]
    _ = ∑' j, ENNReal.ofReal (B j)*C.sampleAnchor 1 false (lagBlock j) := by
      rw [lintegral_tsum]
      · apply tsum_congr
        intro j
        rw [lintegral_const_mul _ (measurable_const.indicator (lagBlock_meas _))]
        exact congrArg (fun x => ENNReal.ofReal (B j)*x) (lintegral_indicator_one (μ := C.sampleAnchor 1 false) (lagBlock_meas j))
      · intro j
        exact (measurable_const.mul (measurable_const.indicator (lagBlock_meas _))).aemeasurable
    _ ≤ _ := ENNReal.tsum_le_tsum (fun j => mul_le_mul_right (lagBlock_mass C j) _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Config}

private theorem block_cross (hX : Measurable X) (hc : UnitCellL4 P X) (i j : ℤ) :
    (∫⁻ ω, blockCount (X ω) i * blockCount (X ω) j ∂P) ≤ 75^2 := by
  let A (j : ℤ) (ω : Ω) := (X ω).realCount (oneCell j)
  let D (j : ℤ) (ω : Ω) := (X ω).realCount (tripleCell j)
  let F (j : ℤ) := A j * D j
  have mA j : Measurable (A j) := (Config.measurable_realCount measurableSet_Ico).comp hX
  have mD j : Measurable (D j) := (Config.measurable_realCount measurableSet_Ico).comp hX
  have mF j : Measurable (F j) := (mA j).mul (mD j)
  have hn (ω : Ω) (x z : ℝ) : ‖(X ω).realCount (Ico x z)‖ₑ = (X ω).count (Ico x z) := by
    rw [Config.realCount,← ofReal_norm_eq_enorm,Real.norm_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal]
    rw [← Config.countingMeasure_apply _ measurableSet_Ico]; exact measure_Ico_lt_top.ne
  have he (k : ℤ) (ω : Ω) : ‖F k ω‖ₑ = blockCount (X ω) k := by
    simp only [F,A,D,Pi.mul_apply,enorm_mul,oneCell,tripleCell,hn,blockCount]
  haveI : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  have hF (k : ℤ) : eLpNorm (F k) 2 P ≤ 75 := by
    have hD : eLpNorm (D k) 4 P ≤ 15 := by
      simpa only [D,tripleCell,show (k:ℝ)-1+3=k+2 by ring] using! cellL4_three hX hc ((k:ℝ)-1)
    exact (eLpNorm_smul_le_mul_eLpNorm (p:=4) (q:=4) (r:=2) (mA k).aestronglyMeasurable (mD k).aestronglyMeasurable).trans
      ((mul_le_mul' (hc k) hD).trans (by norm_num))
  have eq : (∫⁻ ω, blockCount (X ω) i * blockCount (X ω) j ∂P) = eLpNorm (F i*F j) 1 P := by
    rw [eLpNorm_one_eq_lintegral_eNorm ((mF i).mul (mF j)).aestronglyMeasurable]
    simp [Pi.mul_apply,enorm_mul,he]
  rw [eq]
  exact (eLpNorm_smul_le_mul_eLpNorm (p:=2) (q:=2) (r:=1) (mF i).aestronglyMeasurable (mF j).aestronglyMeasurable).trans
    ((mul_le_mul' (hF i) (hF j)).trans (by norm_num))

theorem nearPairMass_second_moment (hX : Measurable X) (hc : UnitCellL4 P X)
    {L δ : ℝ} (hL : 1 ≤ L) (hδ : δ ≤ 1) :
    (∫⁻ ω, nearPairMass (X ω) L δ ^ 2 ∂P) ≤ 1200^2 := by
  obtain ⟨B,hB,hpos,ht,hcell⟩ := QuantWindows.v_cell_sums hL
  let a (j : ℤ) := ENNReal.ofReal (B j)
  let c := ENNReal.ofReal (1/L)
  let Y (j : ℤ) (ω : Ω) := blockCount (X ω) j
  have hY j : Measurable (Y j) := (blockCount_meas _).comp hX
  have max2 (ω : Ω) : nearPairMass (X ω) L δ ^2 ≤ c^2 * ∑' i, ∑' j, (a i*a j)*(Y i ω*Y j ω) := by
    refine (pow_le_pow_left' (nearPairMass_le (X ω) hδ hcell) 2).trans_eq ?_
    rw [mul_pow,sq (∑' _, _),← ENNReal.tsum_mul_right]
    congr 1
    apply tsum_congr
    intro i
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro j
    dsimp [a,Y];ring
  calc
    _ ≤ ∫⁻ ω, c^2 * ∑' i, ∑' j, (a i*a j)*(Y i ω*Y j ω) ∂P := lintegral_mono max2
    _ = c^2* ∑' i, ∑' j, (a i*a j)*(∫⁻ ω, Y i ω*Y j ω ∂P) := by
      have mY (i j : ℤ) : Measurable (fun ω => Y i ω*Y j ω) := (hY i).mul (hY j)
      have mW (i j : ℤ) : Measurable (fun ω => (a i*a j)*(Y i ω*Y j ω)) :=
        measurable_const.mul (mY i j)
      have mRow (i : ℤ) : Measurable (fun ω => ∑' j, (a i*a j)*(Y i ω*Y j ω)) :=
        Measurable.tsum (mW i)
      have mAll : Measurable (fun ω => ∑' i, ∑' j, (a i*a j)*(Y i ω*Y j ω)) :=
        Measurable.tsum mRow
      rw [lintegral_const_mul _ mAll, lintegral_tsum (fun i => (mRow i).aemeasurable)]
      congr 1
      apply tsum_congr
      intro i
      rw [lintegral_tsum (fun j => (mW i j).aemeasurable)]
      apply tsum_congr
      intro j
      rw [lintegral_const_mul _ (mY i j)]
    _ ≤ c^2* ∑' i, ∑' j, (a i*a j)*75^2 := mul_le_mul_right (ENNReal.tsum_le_tsum fun i =>
      ENNReal.tsum_le_tsum fun j => mul_le_mul_right (block_cross hX hc i j) _) _
    _ = (c * (∑' i, a i) * 75)^2 := by
      simp only [mul_assoc,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
      ring
    _ ≤ _ := by
      have bound : c * (∑' i, a i) ≤ 16 := by
        dsimp [a,c]
        rw [← ENNReal.ofReal_tsum_of_nonneg hpos hB,← ENNReal.ofReal_mul (by positivity)]
        have hh := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1/L)
        have he : 1/L*(16*L) = 16 := by field_simp [show L ≠ 0 by linarith]
        exact (ENNReal.ofReal_le_ofReal (hh.trans_eq he)).trans (by norm_num)
      exact pow_le_pow_left' ((mul_le_mul_left bound 75).trans (by norm_num)) 2

theorem nearPairMass_on_event (hX : Measurable X) (hc : UnitCellL4 P X)
    {L δ : ℝ} (hL : 1 ≤ L) (hδ : δ ≤ 1) {E : Set Ω} (hE : MeasurableSet E) :
    (∫⁻ ω in E, nearPairMass (X ω) L δ ∂P) ≤ 1200*(P E)^(1/2:ℝ) := by
  let g (ω : Ω) := nearPairMass (X ω) L δ
  have mg : Measurable g := (nearPairMass_meas _ _).comp hX
  let f := E.indicator (1 : Ω → ℝ≥0∞)
  have mf : Measurable f := measurable_const.indicator hE
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two mg.aemeasurable mf.aemeasurable
  have hgf (ω : Ω) : (g*f) ω = E.indicator g ω := by by_cases hh : ω ∈ E <;> simp [f,hh,Set.indicator]
  have he (ω : Ω) : (f ω)^(2:ℝ) = f ω := by by_cases hh : ω ∈ E <;> simp [f,hh,Set.indicator]
  simp_rw [hgf,he] at H
  rw [lintegral_indicator hE,show (∫⁻ ω, f ω ∂P) = P E from lintegral_indicator_one hE] at H
  refine H.trans (mul_le_mul_left ?_ _)
  have h := nearPairMass_second_moment hX hc hL hδ
  have h' : (∫⁻ ω, (g ω)^(2:ℝ) ∂P) ≤ (1200:ℝ≥0∞)^(2:ℝ) := by simpa only [ENNReal.rpow_ofNat] using! h
  have e := ENNReal.rpow_le_rpow h' (by norm_num : (0:ℝ) ≤ 1/2)
  rwa [← ENNReal.rpow_mul,show (2:ℝ)*(1/2)=1 by norm_num,ENNReal.rpow_one] at e

theorem nearWindowMass_le_full (C : Config) (R δ L : ℝ) :
    ENNReal.ofReal (1/L) * nearWindowMass C R δ (windowWeight L) ≤ nearPairMass C L δ := by
  apply mul_le_mul_right
  rw [nearWindowMass,tsum_subtype (nearPairsIn C R δ) (fun l : Fin 2 ↪ C.Label => windowWeight L (l 0).1 * windowWeight L (l 1).1)]
  simp only [Config.sampleAnchor,Bool.false_eq_true,↓reduceIte,lintegral_sum_measure,lintegral_dirac]
  apply ENNReal.tsum_le_tsum
  intro l
  by_cases h : l ∈ nearPairsIn C R δ
  · rw [Set.indicator_of_mem h]
    have h' : |(l 1).1-(l 0).1| < δ := by rw [abs_sub_comm];exact h.2.2
    simp [nearKernel,anchorChart,h']
  · simp [Set.indicator_of_notMem h]

#print axioms nearPairMass_on_event
#print axioms nearWindowMass_le_full
#print axioms nearPairMass_second_moment
end Work2.W8
