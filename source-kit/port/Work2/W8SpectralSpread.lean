module

public import Work2.W8WindowCorrelation
public import Work2.W8EdgeSnap

@[expose] public section

/-! The convolution of either cutoff with the normalized spectrum of the
actual window. The frequency cost is at most the spectral radius. -/
open MeasureTheory Set
open scoped FourierTransform Convolution
noncomputable section
namespace Work2.QuantWindows
open Cutoffs

def spreadKernel (L : ℝ) (hL : 0<L) := scaleKernel vSpectrumKernel L⁻¹ (inv_pos.mpr hL)

theorem spread_continuous (L : ℝ) (hL : 0<L) : Continuous (spreadKernel L hL).density :=
  continuous_const.mul (((W8.continuous_fourier_wave v_integrable.ofReal).norm.pow 2).comp (continuous_id.div_const _))

theorem spread_inverse (L : ℝ) (hL : 0<L) (x : ℝ) :
    inverse (spreadKernel L hL).density x = ((∫ r : ℝ, v r * v (r+x/L) : ℝ):ℂ) := by
  rw [spreadKernel,inverse_scaleKernel,show L⁻¹*x=x/L by ring]
  exact vCorrelation_inverse _

private theorem compactKernel {a : ℝ} (K : Kernel a) : HasCompactSupport K.density :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal K.support isClosed_Icc)

theorem smoothFrequencyPair {a : ℝ} (K : Kernel a) (hc : Continuous K.density)
    (g : ℝ→ℝ) (hg : Integrable g) (hgn : ∀ x, 0≤g x) (hphys : Integrable (inverse g)) :
    W8.sinePairing (g ⋆ K.density) = (g ⋆ K.density) 0 + ∫ x, (g ⋆ K.density) x * min |x| 1 := by
  apply W8.sinePairing_formula ((compactKernel K).continuous_convolution_right _ hg.locallyIntegrable hc)
    (hg.integrable_convolution _ K.integrable)
  rw [←inverse_eq_inverseWeight]
  have he : inverse (g ⋆ K.density) = fun x => inverse g x*inverse K.density x := funext (inverse_convolution hg K.integrable)
  rw [he]
  apply hphys.norm.mono'
  · apply hphys.aestronglyMeasurable.mul; rw [inverse_eq_inverseWeight]
    exact (W8.continuous_inverseWeight K.integrable).aestronglyMeasurable
  exact ae_of_all _ fun x => by rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (norm_inverse_kernel_le_one K x)

theorem smoothed_plateau {a C : ℝ} (K : Kernel a) (g : ℝ→ℝ) (h : ∀ x, |x|≤a → g x=C) :
    (g ⋆ K.density) 0 = C := by
  rw [convolution_eq_swap]
  change (∫ x, g (0-x)*K.density x)=_
  have he (x : ℝ) : g (0-x)*K.density x=C*K.density x := by
    by_cases hx : K.density x=0
    · simp [hx]
    · rw [h _ (by simpa only [zero_sub,abs_neg] using! abs_le.mpr (K.support hx))]
  simp only [he,integral_const_mul,K.mass,mul_one]

theorem spread_nonneg {a : ℝ} (K : Kernel a) {g : ℝ → ℝ} (hg : ∀ x, 0≤g x) (x : ℝ) :
    0 ≤ (g ⋆ K.density) x := integral_nonneg (fun y => mul_nonneg (hg y) (K.nonneg _))

private theorem moment_integrable {g : ℝ→ℝ} (hg : Integrable g) :
    Integrable (fun x => g x*min |x| 1) := by
  apply hg.norm.mono' (hg.aestronglyMeasurable.mul (continuous_abs.min continuous_const).aestronglyMeasurable)
  exact ae_of_all _ (fun x => by change ‖g x * min |x| 1‖ ≤ ‖g x‖
                                 rw [norm_mul,Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
                                 exact mul_le_of_le_one_right (norm_nonneg _) (min_le_right _ _))

theorem spread_mass_bound {a : ℝ} (K : Kernel a) {g : ℝ→ℝ} (hg : Integrable g) (hn : ∀ x, 0≤g x) :
    (∫ x, (g ⋆ K.density) x * min |x| 1) ≤ ∫ x, g x := by
  have hi := hg.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) K.integrable
  apply (integral_mono (moment_integrable hi) hi (fun x => mul_le_of_le_one_right (spread_nonneg K hn x) (min_le_right _ _))).trans_eq
  rw [integral_convolution _ hg K.integrable,K.mass]
  simp

theorem spread_moment_bound {a : ℝ} (K : Kernel a) (hc : Continuous K.density) {g : ℝ→ℝ} (hg : Integrable g)
    (hn : ∀ x,0≤g x) (hw : Integrable (fun x => g x*(|x|+a))) :
    (∫ x, (g ⋆ K.density) x*min |x| 1) ≤ ∫ x, g x*(|x|+a) := by
  let G (x : ℝ) := g x*(|x|+a)
  apply (integral_mono (moment_integrable (hg.integrable_convolution _ K.integrable))
    (hw.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) K.integrable) (g := G ⋆ K.density) ?_).trans_eq
  · rw [integral_convolution _ hw K.integrable,K.mass];simp [G]
  intro x
  change (∫ y, g y*K.density (x-y))*min |x| 1 ≤ ∫ y, G y*K.density (x-y)
  rw [←integral_mul_const]
  apply integral_mono (((compactKernel K).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hg.locallyIntegrable hc x).mul_const _)
    ((compactKernel K).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hw.locallyIntegrable hc x)
  intro y
  by_cases hK : K.density (x-y)=0
  · simp [hK]
  have hy := abs_le.mpr (K.support hK)
  have htri : |x|≤|y|+a := by
    have h := abs_add_le y (x-y)
    rw [add_sub_cancel] at h
    linarith
  calc
    _ ≤ (g y*K.density (x-y))*(|y|+a) :=
      mul_le_mul_of_nonneg_left ((min_le_left _ _).trans htri) (mul_nonneg (hn _) (K.nonneg _))
    _ = _ := by dsimp [G];ring

theorem weighted_inner {γ : ℝ} (K : Kernel γ) (hp : 0≤γ) (a : ℝ) :
    Integrable (fun x => Cutoffs.inner K x*(|x|+a)) ∧
       (∫ x, Cutoffs.inner K x*(|x|+a)) ≤ 1/4+a*(∫ x, Cutoffs.inner K x) := by
  have hi : Integrable (Cutoffs.inner K) := window_integrable K _
  have hb := box_integrable (1/2:ℝ)
  have hA : Integrable (fun x => Cutoffs.inner K x*|x|) := by
    apply hi.norm.mono' (hi.aestronglyMeasurable.mul continuous_abs.aestronglyMeasurable)
    apply ae_of_all;intro x
    by_cases h : Cutoffs.inner K x=0
    · simp [h]
    · have hx := inner_support K (subset_tsupport _ h)
      change ‖Cutoffs.inner K x * |x|‖ ≤ ‖Cutoffs.inner K x‖
      rw [norm_mul,Real.norm_of_nonneg (abs_nonneg x)]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  let B := Icc (-(1/2):ℝ) (1/2)
  have he (x : ℝ) : box (1/2) x*|x| = B.indicator abs x := by
    by_cases h : x∈B
    · rw [indicator_of_mem h]; change box (1/2) x*|x|=|x|; rw [box,indicator_of_mem h];simp
    · rw [indicator_of_notMem h]; change box (1/2) x*|x|=0;rw [box,indicator_of_notMem h,zero_mul]
  have hB : Integrable (fun x => box (1/2) x*|x|) := by
    simp_rw [he]
    exact (integrable_indicator_iff measurableSet_Icc).2 (continuous_abs.continuousOn.integrableOn_compact isCompact_Icc)
  have hI := integral_mono hA hB (fun x => mul_le_mul_of_nonneg_right (inner_le_halfbox K hp x) (abs_nonneg x))
  have hval : (∫ x, box (1/2) x * |x|) = 1/4 := by
    have h := weighted_halfbox
    have hd (x : ℝ) : (1-|x|)*box (1/2) x = box (1/2) x - box (1/2) x*|x| := by ring
    simp_rw [hd] at h
    rw [integral_sub hb hB,box_integral _ (by norm_num)] at h; linarith
  have hF : (fun x => Cutoffs.inner K x*(|x|+a))=(fun x => Cutoffs.inner K x*|x|+Cutoffs.inner K x*a) := by funext x;ring
  rw [hF]
  refine ⟨hA.add (hi.mul_const _),?_⟩
  rw [integral_add hA (hi.mul_const _), integral_mul_const]
  rw [hval] at hI
  linarith

#print axioms smoothFrequencyPair
#print axioms spread_moment_bound
end Work2.QuantWindows
