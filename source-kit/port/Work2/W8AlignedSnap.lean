module

public import Work2.W8NearTail
public import Work2.W8NearCorrelation
public import Work2.W8WindowReference
public import Work2.W8QuantPhysical
public import Work2.W8AlignmentUpper

@[expose] public section

/-! Signed aligned-window comparison for the actual occurrence pairs. -/
noncomputable section
open MeasureTheory Set Filter Classical
open scoped ENNReal
namespace Work2.W8
open Model QuantWindows Cutoffs

private def nearInside (C : Config) (L R δ : ℝ) :=
  (ENNReal.ofReal (1/L)*nearWindowMass C R δ (windowWeight L)).toReal

private theorem env_one (γ u : ℝ) : envelope γ u ≤ 1 := by
  unfold envelope
  split
  · rfl
  · exact (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans (min_le_left _ _)

private def baseEdge (L : ℝ) (x : Coordinates 2) := v (x 0/L)*v (x 1/L)
private def outsideReal (R : ℝ) (f : ℝ→ℝ) (x : Coordinates 2) :=
  if R < |x 0| ∨ R < |x 1| then f (x 1-x 0) else 0

private theorem inside_real (C : Config) {L : ℝ} (hL : 0<L) (R δ : ℝ) :
    nearInside C L R δ =
      (∑' l : Fin 2 ↪ C.Label, if l∈nearPairsIn C R δ then v ((l 0).1/L)*v ((l 1).1/L) else 0)/L := by
  rw [nearInside,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),nearWindowMass,
    tsum_subtype (nearPairsIn C R δ) (fun l : Fin 2 ↪ C.Label => windowWeight L (l 0).1 * windowWeight L (l 1).1)]
  rw [ENNReal.tsum_toReal_eq (fun l => by rw [Set.indicator];split <;> dsimp [windowWeight] <;> finiteness)]
  simp only [Set.indicator,apply_ite ENNReal.toReal,ENNReal.toReal_mul,windowWeight,
    ENNReal.toReal_ofReal (v_nonneg _),ENNReal.toReal_zero]
  ring

private theorem windowed_real (C : Config) {L : ℝ} (hL : 0<L) (g : ℝ→ℝ) (h : ∀ x,0≤g x) :
    (windowedPairMass C L (fun u=>ENNReal.ofReal (g u))).toReal = Quantitative.weightedPair C L g := by
  rw [windowedPairMass,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp only [Config.sampleAnchor,Bool.false_eq_true,↓reduceIte,lintegral_sum_measure,lintegral_dirac]
  rw [ENNReal.tsum_toReal_eq (fun l => by dsimp [windowWeight];finiteness)]
  simp [Quantitative.weightedPair,weightedEdge,anchorChart,windowWeight,ENNReal.toReal_mul,ENNReal.toReal_ofReal,h,v_nonneg,div_eq_inv_mul]

private theorem outside_real (C : Config) {L : ℝ} (hL : 0<L) (R : ℝ) (g : ℝ→ℝ) (h : ∀ x,0≤g x) :
    (outsidePairMass C L R (fun u=>ENNReal.ofReal (g u))).toReal =
      labelTest C (fun x => baseEdge L x * outsideReal R g x)/L := by
  rw [outsidePairMass,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp only [Config.sampleAnchor,Bool.false_eq_true,↓reduceIte,lintegral_sum_measure,lintegral_dirac]
  rw [ENNReal.tsum_toReal_eq (fun l => by unfold outsideKernel;split <;> dsimp [windowWeight] <;> finiteness)]
  unfold labelTest
  rw [one_div,← div_eq_inv_mul]
  congr 1
  apply tsum_congr
  intro l
  simp [outsideKernel,anchorChart,baseEdge,outsideReal,windowWeight,apply_ite ENNReal.toReal,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal,h,v_nonneg,mul_ite]

private theorem aligned_snap_pointwise (C : Config) {γ δ L R : ℝ} (hγ : 0<γ) (hu : γ<1/8)
    (hδ : 0<δ) (hd : δ≤1/16) (hL : 0<L) (hC : C∈localAligned R δ)
    (hs : Summable (fun l : Fin 2 ↪ C.Label => baseEdge L (fun i => (l i).1))) :
    nearInside C L R δ ≤ Quantitative.weightedPair C L (edgePolynomial γ hγ) +
      4*δ*(windowedPairMass C L (fun u => ENNReal.ofReal (envelope γ u))).toReal +
      (outsidePairMass C L R (fun u => ENNReal.ofReal (envelope γ u))).toReal := by
  letI := Classical.propDecidable
  let fe := edgePolynomial γ hγ
  let g := envelope γ
  let I := Fin 2 ↪ C.Label
  let x (l : I) (i : Fin 2) := (l i).1
  let B (l : I) := baseEdge L (x l)
  let d (l : I) := x l 1-x l 0
  let e (l : I) := B l*fe (d l)
  let f (l : I) := B l*g (d l)
  let o (l : I) := B l*outsideReal R g (x l)
  let n (l : I) := if l∈nearPairsIn C R δ then B l else 0
  have hp (l : I) : 0≤B l := mul_nonneg (v_nonneg _) (v_nonneg _)
  have hf (u : ℝ) : |fe u|≤g u := (Complex.abs_re_le_norm _).trans (edge_inner_envelopes hγ hu u).1
  have hg (u : ℝ) : 0≤g u := envelope_nonneg γ u
  have he : Summable e := Summable.of_norm_bounded hs (fun l => by
    change ‖B l*fe (d l)‖ ≤ B l;rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp _)]
    exact mul_le_of_le_one_right (hp _) ((hf _).trans (env_one _ _)))
  have hF : Summable f := Summable.of_norm_bounded hs (fun l => by
    change ‖B l*g (d l)‖ ≤ B l;rw [Real.norm_of_nonneg (mul_nonneg (hp _) (hg _))]
    exact mul_le_of_le_one_right (hp _) (env_one _ _))
  have ho : Summable o := Summable.of_norm_bounded hs (fun l => by
    change ‖B l*outsideReal R g (x l)‖ ≤ B l
    unfold outsideReal;split
    · rw [Real.norm_of_nonneg (mul_nonneg (hp _) (hg _))]
      exact mul_le_of_le_one_right (hp _) (env_one _ _)
    · simpa using! hp l)
  have hn : Summable n := Summable.of_norm_bounded hs (fun l => by
    change ‖if l∈nearPairsIn C R δ then B l else 0‖ ≤ B l
    split <;> simp [Real.norm_of_nonneg (hp _),hp])
  have term (l : I) : n l ≤ e l + (4*δ)*f l + o l := by
    have hm : l∈nearPairsIn C R δ ↔ |x l 0|≤R ∧ |x l 1|≤R ∧ |d l|<δ := by
      change (_ ∧ _ ∧ |(l 0).1-(l 1).1|<δ) ↔ _
      simp only [closedWindow,Set.mem_Icc,abs_le,d,x,abs_sub_comm (l 1).1 (l 0).1]
    by_cases H : |x l 0|≤R ∧ |x l 1|≤R
    · have hR : ¬(R < |x l 0| ∨ R < |x l 1|) := not_or.mpr ⟨not_lt.mpr H.1,not_lt.mpr H.2⟩
      obtain ⟨k,hk⟩ := (localAligned_iff C R hδ).mp hC ⟨l 1,abs_le.mp H.2⟩ ⟨l 0,abs_le.mp H.1⟩
      have hsnap := (abs_le.mp (edge_snap_on_integer hγ hu hd hk)).1
      change -(4*δ*g (d l)) ≤ fe (d l)-(if |d l|<δ then 1 else 0) at hsnap
      have ht := mul_le_mul_of_nonneg_left (show (if |d l|<δ then 1 else 0)≤fe (d l)+4*δ*g (d l) by linarith) (hp l)
      by_cases h : |d l|<δ <;> simp [n,e,f,o,outsideReal,hm,H.1,H.2,hR,h] at ht ⊢ <;> linarith
    · have hR : R < |x l 0| ∨ R < |x l 1| := by by_contra hp;push_neg at hp;exact H hp
      have hl := mul_le_mul_of_nonneg_left (abs_le.mp (hf (d l))).1 (hp l)
      have hf₀ : 0≤4*δ*(B l*g (d l)) := mul_nonneg (by positivity) (mul_nonneg (hp _) (hg _))
      have hnot : l∉nearPairsIn C R δ := fun h => H ⟨(hm.mp h).1,(hm.mp h).2.1⟩
      simp only [n,if_neg hnot,e,f,o,outsideReal,if_pos hR]
      change 0 ≤ B l*fe (d l)+4*δ*(B l*g (d l))+B l*g (d l)
      linarith
  have zz := hn.tsum_le_tsum term ((he.add (hF.mul_left (4*δ))).add ho)
  rw [(he.add (hF.mul_left (4*δ))).tsum_add ho,he.tsum_add (hF.mul_left (4*δ)),tsum_mul_left] at zz
  rw [inside_real C hL,windowed_real C hL _ hg,outside_real C hL R _ hg]
  change (∑' l,n l)/L ≤ (∑' l,e l)/L+4*δ*((∑' l,f l)/L)+(∑' l,o l)/L
  convert! div_le_div_of_nonneg_right zz hL.le using 1 <;> ring

private theorem inside_meas (L R δ : ℝ) :
    Measurable (fun C : Config => ENNReal.ofReal (1/L)*nearWindowMass C R δ (windowWeight L)) := by
  let A := {x : Coordinates 2 | x 0∈closedWindow R ∧ x 1∈closedWindow R ∧ |x 0-x 1|<δ}
  let g (x : Coordinates 2) := windowWeight L (x 0) * windowWeight L (x 1)
  have hA : MeasurableSet A := ((measurable_pi_apply 0) measurableSet_Icc).inter
    (((measurable_pi_apply 1) measurableSet_Icc).inter (measurableSet_lt (continuous_abs.measurable.comp
      ((measurable_pi_apply 0).sub (measurable_pi_apply 1))) measurable_const))
  have hg : Measurable g := ((windowWeight_meas _).comp (measurable_pi_apply 0)).mul ((windowWeight_meas _).comp (measurable_pi_apply 1))
  apply measurable_const.mul
  have he (C : Config) : nearWindowMass C R δ (windowWeight L) = ∫⁻ x,A.indicator g x ∂absoluteSample 2 C := by
    simp only [absoluteSample,lintegral_sum_measure,lintegral_dirac,nearWindowMass]
    exact tsum_subtype (nearPairsIn C R δ) (fun l : Fin 2 ↪ C.Label => windowWeight L (l 0).1*windowWeight L (l 1).1)
  simp_rw [he]
  exact (Measure.measurable_lintegral (hg.indicator hA)).comp (absoluteSample_measurable 2)

private theorem windowed_meas (L : ℝ) {g : ℝ→ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun C => windowedPairMass C L g) := by
  have h : Measurable (fun z : ℝ×Coordinates 1 => z.2 0) := (measurable_pi_apply 0).comp measurable_snd
  exact measurable_const.mul ((Measure.measurable_lintegral ((((windowWeight_meas _).comp measurable_fst).mul
    ((windowWeight_meas _).comp (measurable_fst.add h))).mul (hg.comp h))).comp (Config.measurable_sampleAnchor 1 false))

private theorem outside_meas (L R : ℝ) {g : ℝ→ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun C => outsidePairMass C L R g) := by
  have h : Measurable (fun z : ℝ×Coordinates 1 => z.2 0) := (measurable_pi_apply 0).comp measurable_snd
  have m : Measurable (fun z : ℝ×Coordinates 1 => z.1+z.2 0) := measurable_fst.add h
  apply measurable_const.mul
  apply (Measure.measurable_lintegral _).comp (Config.measurable_sampleAnchor 1 false)
  unfold outsideKernel
  exact ((((windowWeight_meas _).comp measurable_fst).mul ((windowWeight_meas _).comp m)).mul (hg.comp h)).ite
    ((measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_fst)).union
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp m))) measurable_const

private theorem mean_weight_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}
    (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2) {L : ℝ} (hL : 0<L)
    {g : ℝ→ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, windowedPairMass (X z) L g ∂P) ≤ ∫⁻ u,g u ∂factorialPairReduced P X := by
  rw [mean_windowedPairMass hX hs hm L hg]
  calc
    _ ≤ ENNReal.ofReal (1/L) * (∫⁻ u, ENNReal.ofReal L * g u ∂factorialPairReduced P X) := by
      apply mul_le_mul_right (lintegral_mono _) _
      intro u
      apply mul_le_mul_left
      rw [scaled_overlap hL]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hL.le (v_correlation_bounds _).2.1)
    _ = _ := by rw [lintegral_const_mul _ hg,←mul_assoc,←ENNReal.ofReal_mul (by positivity),one_div_mul_cancel hL.ne',ENNReal.ofReal_one,one_mul]

theorem aligned_snap_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Config}
    (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2) (hc : UnitCellL4 P X)
    {γ δ L R : ℝ} (hγ : 0<γ) (hu : γ<1/8) (hδ : 0<δ) (hd : δ≤1/16) (hL : 0<L) :
    let E := Quantitative.alignmentEvent X R δ
    let J := ∫ u,envelope γ u ∂factorialPairReduced P X
    (∫⁻ z in E, ENNReal.ofReal (1/L)*nearWindowMass (X z) R δ (windowWeight L) ∂P).toReal ≤
      (∫ z in E, Quantitative.weightedPair (X z) L (edgePolynomial γ hγ) ∂P) + 4*δ*J+2*(windowTail L R).toReal*J := by
  classical
  dsimp only
  let E := Quantitative.alignmentEvent X R δ
  let μ := factorialPairReduced P X
  let g := fun u => ENNReal.ofReal (envelope γ u)
  let J := ∫ u,envelope γ u ∂μ
  let T := windowTail L R
  let A (z : Ω) := ENNReal.ofReal (1/L)*nearWindowMass (X z) R δ (windowWeight L)
  let B (z : Ω) := windowedPairMass (X z) L g
  let D (z : Ω) := outsidePairMass (X z) L R g
  let Q (z : Ω) := Quantitative.weightedPair (X z) L (edgePolynomial γ hγ)
  let ν := P.restrict E
  have mE : MeasurableSet E := hX (measurable_localAligned R δ)
  have mg : Measurable g := ENNReal.measurable_ofReal.comp (envelope_continuous hγ).measurable
  have mA : Measurable A := (inside_meas _ _ _).comp hX
  have mB : Measurable B := (windowed_meas L mg).comp hX
  have mD : Measurable D := (outside_meas L R mg).comp hX
  have hi := (envelope_measured_cells hγ (by linarith : γ<1) μ (fun j => factorial_pair_cell_mass hX hc j)).1
  have hJ : (∫⁻ u,g u ∂μ)=ENNReal.ofReal J := (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (envelope_nonneg _))).symm
  have hB : (∫⁻ z,B z ∂ν) ≤ ENNReal.ofReal J := (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)).trans
    ((mean_weight_le hX hs hm hL mg).trans_eq hJ)
  have hD : (∫⁻ z,D z ∂ν) ≤ 2*T*ENNReal.ofReal J := (outsidePairMass_on_event hX hs hm hL R mg E).trans_eq (by rw [hJ])
  have hT : T≠∞ := by
    rw [show T = ENNReal.ofReal (∫ x in {s : ℝ | R/L < |s|},v x) from
      (ofReal_integral_eq_lintegral_ofReal v_integrable.integrableOn (ae_of_all _ v_nonneg)).symm]
    exact ENNReal.ofReal_ne_top
  have hfD : 2*T*ENNReal.ofReal J≠∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hT) ENNReal.ofReal_ne_top
  have hBi := integrable_toReal_of_lintegral_ne_top (μ:=ν) mB.aemeasurable (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB)
  have hDi := integrable_toReal_of_lintegral_ne_top (μ:=ν) mD.aemeasurable (ne_top_of_le_ne_top hfD hD)
  have feh (u : ℝ) : |edgePolynomial γ hγ u|≤1 :=
    (Complex.abs_re_le_norm _).trans (((edge_inner_envelopes hγ hu u).1).trans (env_one _ _))
  have qI : Integrable Q P := ((labelTest_L1 hX (weighted_L1 (edgePolynomial_continuous hγ).measurable feh hX hc hL).1).1).div_const L
  have hbI : Integrable (baseEdge L) (absoluteLaw P X 2) := by
    simpa [baseEdge,weightedEdge] using! (weighted_L1 (f:=fun _=>1) measurable_const (by intro u;norm_num) hX hc hL).1
  have hnF : ∀ᵐ z ∂ν,A z<∞ := by
    have H := ae_summable_labels hX hbI
    filter_upwards [ae_restrict_of_ae (s:=E) H] with z hz
    have hss : Summable (fun l : Fin 2 ↪ (X z).Label => if l∈nearPairsIn (X z) R δ then baseEdge L (fun i=>(l i).1) else 0) :=
      Summable.of_norm_bounded hz (fun l => by
        have hp : 0≤baseEdge L (fun i=>(l i).1) := mul_nonneg (v_nonneg _) (v_nonneg _)
        split <;> simp [Real.norm_of_nonneg hp,hp])
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    rw [nearWindowMass,tsum_subtype (nearPairsIn (X z) R δ) (fun l : Fin 2 ↪ (X z).Label => windowWeight L (l 0).1 * windowWeight L (l 1).1)]
    have hn (l : Fin 2 ↪ (X z).Label) : 0≤(if l∈nearPairsIn (X z) R δ then baseEdge L (fun i=>(l i).1) else 0) := by
      split <;> first | exact mul_nonneg (v_nonneg _) (v_nonneg _) | rfl
    convert! (ENNReal.ofReal_tsum_of_nonneg hn hss ▸ (ENNReal.ofReal_lt_top : ENNReal.ofReal (∑' l,if l∈nearPairsIn (X z) R δ then baseEdge L (fun i=>(l i).1) else 0)<∞)) using 1
    congr 1
    funext l
    by_cases h : l∈nearPairsIn (X z) R δ <;> simp [h,baseEdge,windowWeight,ENNReal.ofReal_mul (v_nonneg _)]
  have hsnap : ∀ᵐ z ∂ν,(A z).toReal ≤ Q z+4*δ*(B z).toReal+(D z).toReal := by
    filter_upwards [ae_restrict_mem (μ:=P) mE,ae_restrict_of_ae (s:=E) (ae_summable_labels hX hbI)] with z hz hz'
    exact aligned_snap_pointwise (X z) hγ hu hδ hd hL hz hz'
  have hj : 0≤J := integral_nonneg (envelope_nonneg _)
  have hiB := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
  have hiD := ENNReal.toReal_mono hfD hD
  rw [←integral_toReal mB.aemeasurable (ae_lt_top' mB.aemeasurable (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB)),ENNReal.toReal_ofReal hj] at hiB
  rw [←integral_toReal mD.aemeasurable (ae_lt_top' mD.aemeasurable (ne_top_of_le_ne_top hfD hD)),ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hj] at hiD
  norm_num only [ENNReal.toReal_ofNat] at hiD
  have H := integral_mono_of_nonneg (ae_of_all ν (fun z => ENNReal.toReal_nonneg (a:=A z)))
    (((qI.mono_measure Measure.restrict_le_self).add (hBi.const_mul (4*δ))).add hDi) hsnap
  change (∫⁻ z,A z ∂ν).toReal ≤ (∫ z,Q z ∂ν)+4*δ*J+2*T.toReal*J
  rw [←integral_toReal mA.aemeasurable hnF]
  simp only [Pi.add_apply] at H
  have hqν : Integrable Q ν := qI.mono_measure Measure.restrict_le_self
  have hplus : Integrable (fun z=>Q z+4*δ*(B z).toReal) ν := hqν.add (hBi.const_mul _)
  rw [integral_add hplus hDi,integral_add hqν (hBi.const_mul (4*δ)),integral_const_mul] at H
  linarith [mul_le_mul_of_nonneg_left hiB (by positivity : 0≤4*δ)]

#print axioms aligned_snap_mean
end Work2.W8
