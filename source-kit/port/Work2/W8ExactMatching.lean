module

public import Work2.W8ExactIntensity
public import Work2.W8AnchorTest
public import Work2.SelfAveraging
public import Work2.CutoffApplication
public import Work2.PairMatched

@[expose] public section

/-! Reduced matching on the full process and on the unit-grid event. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SchwartzMap
open scoped ENNReal Topology FourierTransform
namespace Work2.W8
open Model Windows
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Config}

theorem factorial_match_strict (hX : Measurable X) (hs : Stationary P X)
    (hm : LocalMoment P X 2) (h₂ : Matches P X 2) (f : SchwartzMap ℝ ℂ)
    {b : ℝ} (hb : b < 1) (hf : tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Icc (-b) b)
    (hi : Integrable f (factorialPairReduced P X)) :
    (∫ u, f u ∂factorialPairReduced P X) = ∫ u, f u*(1-(sineKernel u:ℂ)^2) := by
  obtain ⟨w,hw,_,ht,_⟩ := matched_anchored_pair h₂ f hb hf
  have h := (h₂ _ ht).trans (reference_anchoredPair w f)
  have ha := factorial_pair_anchor hX hs hm w.integrable hi
  have he : (anchoredPair w f : Coordinates 2 → ℂ) = fun x => w (x 0)*f (x 1-x 0) := funext (anchoredPair_apply w f)
  rw [he,ha,hw,one_mul,one_mul] at h
  simpa only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow] using! h

theorem pairReference_re (f : SchwartzMap ℝ ℂ) :
    pairReferenceValue f = (∫ u, f u*(1-(sineKernel u:ℂ)^2)).re := by
  have hS : Integrable (fun x => f x * (sineKernel x:ℂ)^2) := by
    apply f.integrable.norm.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    apply ae_of_all
    intro x
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one _))
  have hI : Integrable (fun x => f x * (1-(sineKernel x:ℂ)^2)) := by
    simpa only [mul_sub,mul_one] using! f.integrable.sub hS
  rw [← RCLike.re_eq_complex_re, ← integral_re hI]
  unfold pairReferenceValue
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change _ = (f t * (1-(sineKernel t:ℂ)^2)).re
  have he : (1-(sineKernel t:ℂ)^2) = ((1-(sineKernel t)^2:ℝ):ℂ) := by push_cast; rfl
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem conditional_factorial_match (hX : Measurable X) (hs : Stationary P X)
    (hu : UnitIntensity P X) (hm : LocalMoment P X 4)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported)
    (h₂ : Matches P X 2) (h₃ : Matches P X 3) (h₄ : Matches P X 4)
    (hp : P (unitEvent X) ≠ 0) (f : SchwartzMap ℝ ℂ)
    {b : ℝ} (hb : b < 1/2) (hf : tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Icc (-b) b)
    (hr : ∀ x, star (f x) = f x) (hi : Integrable f (factorialPairReduced (cond P (unitEvent X)) X)) :
    (∫ u, f u ∂factorialPairReduced (cond P (unitEvent X)) X).re = pairReferenceValue f := by
  let E := unitEvent X
  let ν := cond P E
  let w := cutoffTest 0
  have hw : tsupport (𝓕 (w : ℝ → ℂ)) ⊆ Icc (-1) 1 := by
    apply (cutoffTest_band 0).trans
    have hh := cutoff_radius_lt_half 0
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hpos : 0 < P.real E := ENNReal.toReal_pos hp (measure_ne_top P _)
  have hlim := lattice_conditional_pair_mean hX hs hu hm hl h₂ h₃ h₄ w f hb hw hf
    (cutoffTest_real 0) hr (cutoffTest_integral 0) (measurable_unitEvent hX) hpos
  have hm₂ : LocalMoment P X 2 := hm.lower hX (by decide)
  have hst := stationary_unitEvent hX hs
  have hconst : ∀ L : ℝ, 0 < L →
      (∫ ω in E, (spatialPair w f L (X ω)).re ∂P)/P.real E =
        (∫ u, f u ∂factorialPairReduced ν X).re := by
    intro L hL
    let A := fun x : ℝ => w (x/L)
    have hA : Integrable A := w.integrable.comp_div hL.ne'
    have hA₀ : (∫ x, A x) = (L:ℂ) := by
      simp [A,Measure.integral_comp_div,abs_of_pos hL, w,cutoffTest_integral,Complex.real_smul]
    have ht := factorial_pair_anchor hX hst (localMoment_cond hp hm₂) hA hi
    let F := pairTestAt w f L hL
    have hF : (F : Coordinates 2 → ℂ) = fun x => A (x 0)*f (x 1-x 0) := funext (pairTestAt_apply w f L hL)
    have hIs : Integrable (fun ω => (X ω).factorialSum F) ν :=
      ((integrable_factorial hX hs hu hl (by decide) hm₂ F).restrict).smul_measure (ENNReal.inv_ne_top.mpr hp)
    have hmean : (∫ ω, spatialPair w f L (X ω) ∂ν) = ∫ u, f u ∂factorialPairReduced ν X := by
      rw [←hF,hA₀] at ht
      simp only [spatialPair,dif_pos hL,integral_div]
      change (∫ ω, (X ω).factorialSum F ∂ν) / (L:ℂ) = _
      rw [ht]
      exact mul_div_cancel_left₀ _ (by exact_mod_cast hL.ne')
    have hIs' : Integrable (fun ω => spatialPair w f L (X ω)) ν := by
      simpa only [spatialPair,dif_pos hL,F] using! hIs.div_const (L:ℂ)
    rw [← hmean,← RCLike.re_eq_complex_re,←integral_re hIs', show ν = (P E)⁻¹ • P.restrict E from rfl,
      integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,←measureReal_def]
    simp [div_eq_inv_mul]
  have hh : Tendsto (fun L => (∫ ω in E, (spatialPair w f L (X ω)).re ∂P)/P.real E)
      atTop (𝓝 (∫ u, f u ∂factorialPairReduced ν X).re) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    exact (hconst L hL).symm
  exact tendsto_nhds_unique hh hlim

#print axioms factorial_match_strict
#print axioms conditional_factorial_match
end Work2.W8
