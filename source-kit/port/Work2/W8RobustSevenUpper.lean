module

public import Work2.W8RobustSevenQuadratic
public import Work2.W8RobustPartition
public import Work2.W8AlignedSnap
public import Work2.W8WindowTailScale
public import Work2.QuantUpperBudget
public import Work2.ShortDefect

@[expose] public section

/-! Appendix A's second competing inequality, for the actual process and
the manuscript's seven sufficient tests. -/
noncomputable section
open MeasureTheory Set
namespace Work2.W8
open Model Quantitative QuantWindows Cutoffs

theorem seven_near_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω→Config} (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 3)
    {d M : ℝ} (hd : d<1/2) (hM : 1≤M) (ht' : scale M≤1/16)
    (hD : defectMass P X M (radius M d)≤2*M⁻¹^2) (hseven : SevenBounds P X (scale M) (scale_pos (by linarith))) :
    (factorialPairReduced P X).real (Ioo (-(radius M d)) (radius M d)) ≤
      5/16*P.real (alignmentEvent X (Rscale (scale M)) (radius M d))+50*scale M := by
  let t := scale M
  let L := Lscale t
  let R := Rscale t
  let δ := radius M d
  let E := alignmentEvent X R δ
  let κ := factorialPairReduced P X
  let A := κ.real (Ioo (-δ) δ)
  let D := κ.real (defectSet M δ)
  let J := ∫ u,envelope t u ∂κ
  let Tv := (windowTail L R).toReal
  let Z := (positiveTripleMass P X).toReal
  let p := P.real E
  have hMp : 0<M := by linarith
  have ht : 0<t := scale_pos hMp
  have ht1 : t≤1 := (show t≤1/16 from ht').trans (by norm_num)
  have htt : t<1/8 := (show t≤1/16 from ht').trans_lt (by norm_num)
  have hl : 10^4/t≤L := Lscale_lower ht ht1
  have hL : 1≤L := (by rw [le_div_iff₀ ht];linarith : 1≤10^4/t).trans hl
  have hLp : 0<L := by linarith
  obtain ⟨hR,hRM,h12⟩ := large_window_sizes hM ht'
  have hδ : 0<δ := radius_pos hd hMp
  have hδM : δ≤M⁻¹ := min_le_left _ _
  have hδ16 : δ≤1/16 := by
    have hMbig : 16≤M := by nlinarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ ht.le ht1 (n:=4)) hMp.le,scale_fourth hMp]
    exact hδM.trans (by rw [←one_div,div_le_div_iff₀ hMp (by norm_num)];linarith)
  have hcopy := hseven
  obtain ⟨_,hcell,hsigned,_,_,_,_⟩ := hcopy
  have hm2 := hm.lower hX (by decide : 2≤3)
  have hA := nearPairMass_lower hX hs hm2 hcell hLp hδ.le (by linarith : δ≤1)
  have hpart := near_partition hX hs hm hcell (L:=L) (R:=R) (M:=M) (δ:=δ) hR hRM hL hδ hδ16
  have hsnap := aligned_snap_mean (R:=R) hX hs hm2 hcell ht htt hδ hδ16 hLp
  have hq := seven_quadratic_event hX hs hm2 ht ht' hseven (hX (measurable_localAligned R δ))
  have herr : A≤5/16*p+42*t+200*δ/L+4*δ*J+2*(A+J)*Tv+1200*Real.sqrt (2*R*D)+5120*R^2*Z := by
    let N := (∫⁻ ω,nearPairMass (X ω) L δ ∂P).toReal
    let I := (∫⁻ ω in E, ENNReal.ofReal (1/L)*nearWindowMass (X ω) R δ (windowWeight L) ∂P).toReal
    let Q := ∫ ω in E,weightedPair (X ω) L (edgeMark t ht) ∂P
    change A≤N+200*δ/L at hA
    change N≤I+5120*R^2*Z+1200*Real.sqrt (2*R*D)+2*Tv*A at hpart
    change I≤Q+4*δ*J+2*Tv*J at hsnap
    change Q≤5/16*p+42*t at hq
    linarith only [hA,hpart,hsnap,hq]
  have hmass := appendix_qJ (P:=P) (X:=X) hX hcell ht (by linarith : t<1) (by linarith : δ≤1)
  have h3 := positive_triple_bound hX hs hm hcell h12 hδ16 hδ.le hsigned
  have htail : Tv≤0.002*t^(21/16:ℝ) := by
    rw [show Tv=∫ s in {s : ℝ | R/L < |s|},v s from windowTail_toReal L R]
    rw [show (0.002:ℝ)=2/1000 by norm_num]
    exact (window_tail_scaled ht ht1 hLp (R:=R) rfl).2.2.le
  exact upper_budget hMp ht1 hδM hδ.le hD measureReal_nonneg hmass.1 hmass.2 htail
    ENNReal.toReal_nonneg h3 herr

/-- The complete robust seven-statistic criterion for closed short-gap mass. -/
theorem shortMass_of_seven {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω→Config} (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 3)
    {d M : ℝ} (hd : 0<d) (hd' : d<1/2) (hM : 1≤M) (ht' : scale M≤1/16)
    (hD : defectMass P X M (radius M d)≤2*M⁻¹^2) (hseven : SevenBounds P X (scale M) (scale_pos (by linarith))) :
    shortMass P X d ≤ 200*scale M := by
  have hMp : 0<M := by linarith
  have ht := scale_pos hMp
  have hm2 := hm.lower hX (by decide : 2≤3)
  exact robust_from_alignment_estimates hX hm2 ht hd hd' hM (large_defect_budget hM hD ht')
    (seven_alignment_upper hX hs hm2 ht ht' hd' hM (scale_fourth hMp) hD hseven)
    (seven_near_upper hX hs hm hd' hM ht' hD hseven)

#print axioms shortMass_of_seven
#print axioms seven_near_upper
end Work2.W8
