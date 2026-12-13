module

public import Work2.W8RefMeanGap
public import Work2.W8NyquistField
public import Work2.W8WindowBand

@[expose] public section

/-! The exact sine density variance, reduced by the ordinary two-point
spectral identity to the triangular area of its Fourier band. -/
open MeasureTheory Set
open scoped FourierTransform ComplexConjugate
noncomputable section
namespace Work2.QuantWindows
open Model

private def hfun (L x : ℝ) := w (x/L)/L

private theorem hfun_fourier {L : ℝ} (hL : 0<L) (ξ : ℝ) :
    𝓕 (fun x => (hfun L x:ℂ)) ξ = 𝓕 (fun x => (w x:ℂ)) (L*ξ) := by
  rw [W8.fourier_wave,W8.fourier_wave]
  let F (x : ℝ) := (w x:ℂ)*modulation (L*ξ) (-x)
  have he (x : ℝ) : (hfun L x:ℂ)*modulation ξ (-x) = F (x/L)/(L:ℂ) := by
    have h : modulation ξ (-x)=modulation (L*ξ) (-(x/L)) := by unfold modulation;rw [show 2*Real.pi*(L*ξ)*(-(x/L))=2*Real.pi*ξ*(-x) by field_simp <;> ring]
    simp only [h,hfun,Complex.ofReal_div,F,div_mul_eq_mul_div]
  simp_rw [he,integral_div,Measure.integral_comp_div,abs_of_pos hL,Complex.real_smul]
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hL.ne')]

private theorem abs_band_area {s : ℝ} (hs : 0<s) : (∫ x in Icc (-s) s, |x|)=s^2 := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -s≤s),
    ←intervalIntegral.integral_add_adjacent_intervals (continuous_abs.intervalIntegrable (-s) 0) (continuous_abs.intervalIntegrable 0 s)]
  have hneg : (∫ x in (-s)..0, |x|)=∫ x in (-s)..0, -x := by
    apply intervalIntegral.integral_congr;rw [uIcc_of_le (by linarith : -s≤0)];exact fun _ hx => abs_of_nonpos hx.2
  have hpos : (∫ x in (0:ℝ)..s, |x|)=∫ x in (0:ℝ)..s, x := by
    apply intervalIntegral.integral_congr;rw [uIcc_of_le hs.le];exact fun _ hx => abs_of_nonneg hx.1
  rw [hneg,hpos,intervalIntegral.integral_neg,integral_id,integral_id];ring

set_option backward.isDefEq.respectTransparency false in
theorem density_reference_variance {L : ℝ} (hL : 0<L) :
    W8.refMean w (fun _ => 1) L / L + (∫ x, w x^2)/L - 1 ≤ (4*L^2)⁻¹ := by
  let f := hfun L
  let g (x : ℝ) := (f x:ℂ)
  let b (ξ : ℝ) := ‖𝓕 g ξ‖^2
  let s := 1/(2*L)
  have hsp : 0<s := by dsimp [s];positivity
  have hi : Integrable f := (w_integrable.comp_div hL.ne').div_const _
  have hc : Continuous f := (w_continuous.comp (continuous_id.div_const _)).div_const _
  have hn (x : ℝ) : 0≤f x := div_nonneg (w_nonneg _) hL.le
  have hmass : (∫ x,f x)=1 := by
    dsimp only [f,hfun];rw [integral_div,Measure.integral_comp_div,integral_w,abs_of_pos hL,smul_eq_mul,mul_one,div_self hL.ne']
  have hband : tsupport (𝓕 g) ⊆ Icc (-s) s := by
    apply closure_minimal _ isClosed_Icc
    intro ξ hξ
    have h' := abs_le.mpr (w_fourier_band (subset_tsupport _ (show 𝓕 (fun x => (w x:ℂ)) (L*ξ)≠0 from
       by rw [←hfun_fourier hL];exact hξ)))
    rw [abs_mul,abs_of_pos hL] at h'
    apply abs_le.mp
    rw [show s=(1/2:ℝ)/L by dsimp [s];ring,le_div_iff₀ hL];linarith
  have hK : HasCompactSupport (𝓕 g) := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hband
  have hgb (u : ℝ) : W8.inverseWeight b u=((∫ y, f y*f (y+u):ℝ):ℂ) := by
    have HH := W8.fourier_autocorrelation (Complex.continuous_ofReal.comp hc) hi.ofReal
      (W8.continuous_transform_integrable_of_compact hi.ofReal hK) u
    simpa only [b,g,Function.comp_apply,W8.autocorrelation,Complex.conj_ofReal,←Complex.ofReal_mul,integral_complex_ofReal] using! HH
  have hG : Integrable (fun z : ℝ×ℝ => f z.1*f (z.1+z.2)) := by
    exact ((measurePreserving_prod_add volume volume).integrable_comp_emb (MeasurableEquiv.shearAddRight ℝ).measurableEmbedding).2 (hi.mul_prod hi)
  have hIb : Integrable (W8.inverseWeight b) := (funext hgb).symm ▸ hG.integral_prod_right.ofReal
  have hcb : Continuous b := (W8.continuous_fourier_wave hi.ofReal).norm.pow 2
  have hKb : HasCompactSupport b := HasCompactSupport.intro (K:=tsupport (𝓕 g)) hK
    (fun ξ h => by dsimp [b];rw [image_eq_zero_of_notMem_tsupport h];simp)
  have hib : Integrable b := hcb.integrable_of_hasCompactSupport hKb
  have h0 : b 0=1 := by
    simp only [b,W8.fourier_wave,modulation,mul_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one,g,integral_complex_ofReal,hmass,Complex.ofReal_one,norm_one,one_pow]
  have hbn (ξ : ℝ) : b ξ≤1 := W8.waveWeight_square hi.ofReal (by
    change (∫ x, ‖(f x:ℂ)‖)≤1
    simp only [Complex.norm_real,Real.norm_of_nonneg (hn _),hmass,le_rfl]) ξ
  have hP := W8.sinePairing_formula hcb hib hIb
  rw [h0] at hP
  have hlim : (∫ ξ, b ξ*min |ξ| 1) ≤ s^2 := by
    let I := Icc (-s) s
    have hC : Integrable (I.indicator abs) := (integrable_indicator_iff measurableSet_Icc).2 (continuous_abs.continuousOn.integrableOn_compact isCompact_Icc)
    have hB : Integrable (fun ξ => b ξ*min |ξ| 1) := by
      apply hib.norm.mono' ((hcb.mul (continuous_abs.min continuous_const)).aestronglyMeasurable)
      exact ae_of_all _ (fun x => by change ‖b x*min |x| 1‖ ≤ ‖b x‖;rw [norm_mul,Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one)];exact mul_le_of_le_one_right (norm_nonneg _) (min_le_right _ _))
    have H := integral_mono hB hC (fun x => by
      by_cases hx : x∈I
      · rw [indicator_of_mem hx]; exact (mul_le_of_le_one_left (le_min (abs_nonneg _) zero_le_one) (hbn x)).trans (min_le_left _ _)
      · rw [indicator_of_notMem hx];change ‖𝓕 g x‖^2 * min |x| 1≤0;rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hband h))];simp)
    rwa [integral_indicator measurableSet_Icc,abs_band_area hsp] at H
  have href : W8.refMean w (fun _ => 1) L/L = ∫ u, (∫ y, f y*f (y+u))*(1-sineKernel u^2) := by
    let H (z : ℝ×ℝ) := f z.1*f (z.1+z.2)*(1-sineKernel z.2^2)
    have hI : Integrable H := by
      apply hG.norm.mono' (by apply Continuous.aestronglyMeasurable;dsimp [H];fun_prop)
      apply ae_of_all;intro z
      change ‖(f z.1*f (z.1+z.2))*(1-sineKernel z.2^2)‖≤‖f z.1*f (z.1+z.2)‖
      rw [norm_mul,Real.norm_eq_abs (1-sineKernel z.2^2)]
      apply mul_le_of_le_one_right (norm_nonneg _);apply abs_le.mpr
      have hS := pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one z.2) (n:=2)
      rw [sq_abs] at hS;constructor <;> nlinarith [sq_nonneg (sineKernel z.2)]
    rw [←show (∫ z : ℝ×ℝ, H z)=∫ u, (∫ y, f y*f (y+u))*(1-sineKernel u^2) from by
      exact (integral_prod_symm _ hI).trans (by simp only [H,integral_mul_const])]
    unfold W8.refMean
    rw [←pairChart_preserving.integral_comp pairChart.measurableEmbedding,←integral_div,←integral_div]
    apply integral_congr_ae;apply ae_of_all;intro z
    have hρ : sineDensity (pairChart z)=1-sineKernel z.2^2 := by
      unfold sineDensity; rw [Matrix.det_fin_two]; simp [show z.1-(z.1+z.2)= -z.2 by ring,sq]
    simp only [H,f,hfun,W8.weightedEdge,pairChart_zero,pairChart_one,hρ,mul_one]
    ring
  have hd : (∫ x, f x*f (x+0)) = (∫ x,w x^2)/L := by
    simp only [f,hfun,add_zero,←sq,div_pow,integral_div,Measure.integral_comp_div (fun x => w x^2) L,abs_of_pos hL,smul_eq_mul]
    field_simp <;> ring
  have hR : W8.sinePairing b = (∫ x,w x^2)/L+W8.refMean w (fun _ => 1) L/L := by
    rw [W8.sinePairing,href]
    have h (u : ℝ) : W8.inverseWeight b u*(1-(sineKernel u:ℂ)^2)=(((∫ y,f y*f (y+u))*(1-sineKernel u^2):ℝ):ℂ) := by rw [hgb];push_cast;rfl
    simp_rw [h]
    simp only [hgb,integral_complex_ofReal,Complex.add_re,Complex.ofReal_re,hd]
  have hcap : s^2=(4*L^2)⁻¹ := by dsimp [s];ring
  linarith

#print axioms density_reference_variance
end Work2.QuantWindows
