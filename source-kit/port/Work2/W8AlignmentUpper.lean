module

public import Work2.W8NyquistComparison
public import Work2.W8WindowMoments
public import Work2.W8NyquistScales
public import Work2.W8WindowTails
public import Work2.W8WindowBand
public import Work2.W8RobustGeometry
public import Work2.W8RobustEvents

@[expose] public section

/-! The first probabilistic inequality of Appendix A, specialized to the
actual seven bounds and physical windows of version 0.9.4. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal FourierTransform
namespace Work2.Quantitative
open Model W8 QuantWindows

def alignmentEvent (X : Ω → Config) (R δ : ℝ) := X ⁻¹' localAligned R δ
def densityWindow (L x : ℝ) := L⁻¹*w (x/L)
def outsideWindow (L R : ℝ) := (closedWindow R)ᶜ.indicator (densityWindow L)
def oscillatoryWindow (L : ℝ) := modulatedWindow L (fun x => (w x:ℂ))

theorem count_sum (C : Config) (L : ℝ) : (∑' a : C.Label,densityWindow L a.1)=windowCount C L := by
  simp only [densityWindow,windowCount,tsum_mul_left,div_eq_inv_mul]

theorem density_positive {L : ℝ} (hL : 0<L) (x : ℝ) : 0≤densityWindow L x :=
  mul_nonneg (inv_nonneg.mpr hL.le) (w_nonneg _)

theorem density_integrable {L : ℝ} (hL : 0<L) : Integrable (densityWindow L) :=
  (w_integrable.comp_div hL.ne').const_mul _

theorem density_mass {L : ℝ} (hL : 0<L) : ∫ x,densityWindow L x=1 := by
  simp only [densityWindow,integral_const_mul,Measure.integral_comp_div,abs_of_pos hL,smul_eq_mul,integral_w,mul_one,inv_mul_cancel₀ hL.ne']

private theorem outside_mass {L R : ℝ} (hL : 0<L) :
    (∫ x, outsideWindow L R x) = ∫ x in {s : ℝ | R/L < |s|}, w x := by
  classical
  let J := {s : ℝ | R/L < |s|}
  have he (x : ℝ) : outsideWindow L R x = L⁻¹*J.indicator w (x/L) := by
    have hb : x∈(closedWindow R)ᶜ ↔ x/L∈J := by
      change ¬(-R≤x ∧ x≤R) ↔ R/L < |x/L|
      rw [abs_div,abs_of_pos hL,div_lt_div_iff_of_pos_right hL,←not_le,abs_le]
    by_cases hx : x∈(closedWindow R)ᶜ
    · simp only [outsideWindow,indicator_of_mem hx,indicator_of_mem (hb.mp hx),densityWindow]
    · simp only [outsideWindow,indicator_of_notMem hx,indicator_of_notMem (mt hb.mpr hx),mul_zero]
  simp only [he,integral_const_mul,Measure.integral_comp_div,abs_of_pos hL,smul_eq_mul,←mul_assoc,inv_mul_cancel₀ hL.ne',one_mul]
  exact integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)

theorem physical_envelope {L : ℝ} (hL : 1≤L) : HasCellEnvelope (fun x => (densityWindow L x:ℂ)) := by
  obtain ⟨A,hA,hn,hb⟩ := w_cellEnvelope hL
  have hLp : 0<L := by linarith
  refine ⟨fun j => L⁻¹*A j,hA.mul_left _,fun j => mul_nonneg (inv_nonneg.mpr hLp.le) (hn j),?_⟩
  intro j x hx
  simpa only [densityWindow,Complex.ofReal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hLp)]
    using mul_le_mul_of_nonneg_left (hb j x hx) (inv_nonneg.mpr hLp.le)

private theorem physical_field {L : ℝ} (x : ℝ) : oscillatoryWindow L x=(densityWindow L x:ℂ)*modulation 1 x := by
  simp only [oscillatoryWindow,modulatedWindow,densityWindow,Complex.ofReal_mul,mul_assoc]

theorem seven_alignment_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω→Config} (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {d M t : ℝ} (ht : 0<t) (ht' : t≤1/16) (hd : d<1/2) (hM : 1≤M) (hscale : t^4*M=10^24)
    (hD : defectMass P X M (radius M d) ≤ 2*M⁻¹^2) (hseven : SevenBounds P X t ht) :
    P.real (alignmentEvent X (Rscale t) (radius M d)) ≤ 20/9*(factorialPairReduced P X).real (Ioo (-(radius M d)) (radius M d))+6*t := by
  classical
  let L := Lscale t
  let R := Rscale t
  let δ := radius M d
  let E := alignmentEvent X R δ
  let N (ω : Ω) := windowCount (X ω) L
  let O (ω : Ω) := ∑' a : (X ω).Label,outsideWindow L R a.1
  let Z (ω : Ω) := ∑' a : (X ω).Label,oscillatoryWindow L a.1
  let B (ξ : ℝ) := ‖𝓕 (oscillatoryWindow L) ξ‖^2
  have hMp : 0<M := by linarith
  have ht1 : t≤1 := by linarith
  have hLl : 10^4/t≤L := Lscale_lower ht ht1
  have hLs : 10/t≤L := (div_le_div_of_nonneg_right (by norm_num) ht.le).trans hLl
  have hL : 1≤L := (by rw [le_div_iff₀ ht];linarith : 1≤10/t).trans hLs
  have hLp : 0<L := by linarith
  have hδ : 0<δ := radius_pos hd hMp
  have hδ' : δ≤M⁻¹ := min_le_left _ _
  have hdi : δ≤1/16 := by
    have h4 : t^4≤1 := pow_le_one₀ ht.le ht1
    have hMbig : 16≤M := by nlinarith only [mul_le_mul_of_nonneg_right h4 hMp.le,hscale]
    exact hδ'.trans (by rw [←one_div,div_le_div_iff₀ hMp (by norm_num)];linarith)
  obtain ⟨hl,hcell,_,hcentral,hNs,_,_⟩ := hseven
  have hm1 : LocalMoment P X 1 := hm.lower hX (by decide)
  have hNi := linear_statistic_campbell hX hs hm1 (density_integrable hLp)
  simp only [count_sum,density_mass hLp,smul_eq_mul,mul_one] at hNi
  have hO' : Integrable (outsideWindow L R) := (density_integrable hLp).indicator (measurableSet_Icc.compl)
  have hOi := linear_statistic_campbell hX hs hm1 hO'
  rw [outside_mass hLp,smul_eq_mul] at hOi
  have heN := physical_envelope hL
  have hcN : Continuous (fun x => (densityWindow L x:ℂ)) := Complex.continuous_ofReal.comp (continuous_const.mul (w_continuous.comp (continuous_id.div_const L)))
  have hN2 := window_square_integrable hX hs hm hcN.measurable (density_integrable hLp).ofReal heN
  simp only [←Complex.ofReal_tsum,Complex.norm_real,Real.norm_eq_abs,sq_abs,count_sum] at hN2
  have hNsI : Integrable (fun ω => (N ω-1)^2) P := by
    convert! (hN2.sub (hNi.1.const_mul 2)).add (integrable_const (1:ℝ)) using 1
    funext ω;change (N ω-1)^2=(N ω)^2-2*N ω+1;ring
  have hbudget := density_budget (N:=N) hNi.1 hNsI ht hLl hNs
  have hgC : Continuous (fun x => (w x:ℂ)) := Complex.continuous_ofReal.comp w_continuous
  have hgi : Integrable (fun x => (w x:ℂ)) := w_integrable.ofReal
  have hZi := modulatedWindow_integrable hgC hgi hLp
  have hZc := modulatedWindow_continuous hgC L
  have hZe := modulatedWindow_envelope (g:=fun x => (w x:ℂ)) hLp (w_cellEnvelope hL)
  have hBsupport (ξ : ℝ) (h : 𝓕 (oscillatoryWindow L) ξ≠0) : |ξ-1|≤t/20 :=
    modulatedWindow_band hLp hLs ht w_fourier_band h
  have hcompact : HasCompactSupport (𝓕 (oscillatoryWindow L)) := by
    apply HasCompactSupport.intro (K:=Icc (1-t/20) (1+t/20)) isCompact_Icc
    intro x hx
    apply Classical.byContradiction
    intro hh
    have ha := abs_le.mp (hBsupport x hh)
    exact hx ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hbi : AdmissibleWeight B := weight_window_admissible hZc hZi hZe hcompact
  have hBup (ξ : ℝ) : B ξ≤1 := by
    change ‖𝓕 (modulatedWindow L (fun x => (w x:ℂ))) ξ‖^2≤1
    rw [modulatedWindow_fourier _ hLp]
    exact waveWeight_square hgi (by simp only [Complex.norm_real,Real.norm_of_nonneg (w_nonneg _),integral_w,le_rfl]) _
  have H := qmass (B:=B) hX hs hm hcell hM ht ht' hδ hdi hbi hBup
    (fun ξ h => hBsupport ξ (fun hz => h (by simp [B,hz]))) hcentral
  have hZeq := window_square_pairing hX hs hm hZc hZi hZe hcompact
  have hZ2 := window_square_integrable hX hs hm hZc.measurable hZi hZe
  change (∫ ω, ‖Z ω‖^2 ∂P)=pairing (reducedPairMeasure P X) B at hZeq
  rw [←hZeq] at H
  have hme : MeasurableSet E := hX (measurable_localAligned R δ)
  have hsum := ae_summable_window hX hs hm hcN.measurable (density_integrable hLp).ofReal heN
  have hal : ∀ᵐ ω ∂P.restrict E, (1-2*Real.pi*δ)*N ω-2*O ω≤‖Z ω‖ := by
    filter_upwards [ae_restrict_mem (μ:=P) hme,ae_restrict_of_ae hsum] with ω hω hh
    have hs' : Summable (fun a : (X ω).Label => densityWindow L a.1) := by
      simpa only [Complex.norm_real,Real.norm_of_nonneg (density_positive hLp _)] using! hh
    have ha := aligned_phase_mass (X ω) hdi hδ hω (fun a => densityWindow L a.1) (fun a => density_positive hLp _) hs'
    convert! ha using 1
    · simp only [N,O,count_sum,outsideWindow,indicator_apply,mem_compl_iff,ite_not]
    · simp only [Z,physical_field]
  have hOpos (ω : Ω) : 0≤O ω := tsum_nonneg (fun a => indicator_nonneg (fun x _ => density_positive hLp x) _)
  have hNpos (ω : Ω) : 0≤N ω := by dsimp only [N];rw [←count_sum];exact tsum_nonneg (fun a => density_positive hLp _)
  have hp := alignment_probability hme Z N O (2*Real.pi*δ) (by positivity) hZ2 hNi.1 hOi.1
    (ae_of_all _ hNpos) (ae_of_all _ hOpos) hal
  have hnMean : (∫ω,N ω ∂P)=(processIntensity P X).toReal := hNi.2
  rw [hnMean] at hp
  have htail := (w_tail_le_v (b:=R/L)).trans ((window_tail (nyquist_tail_scale ht ht1).1).trans (nyquist_tail_scale ht ht1).2)
  have ho : (∫ω,O ω ∂P)≤(processIntensity P X).toReal*(t/500) :=
    hOi.2.le.trans (mul_le_mul_of_nonneg_left htail ENNReal.toReal_nonneg)
  apply upper_probability_arithmetic ht ht1 hMp hscale hδ.le hδ' hD hl H hbudget ho
  convert! hp using 1 <;> ring

#print axioms seven_alignment_upper
end Work2.Quantitative
