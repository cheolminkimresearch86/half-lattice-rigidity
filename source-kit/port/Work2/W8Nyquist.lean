module

public import Work2.W8PositiveWeights
public import Work2.W8CutoffEnvelope
public import Work2.W8ExactCutoffBounds

@[expose] public section

/-! The concrete Nyquist window and its estimates on nonzero good
half-integer differences and outside the comparison interval. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Work2.W8
open Cutoffs

def nyquistWeight (γ : ℝ) (hγ : 0<γ) : ℝ → ℝ := window (polynomialKernel γ hγ) 1

def nyquistTest (γ : ℝ) (hγ : 0<γ) := inverseWeight (nyquistWeight γ hγ)

theorem nyquistTest_formula {γ : ℝ} (hγ : 0<γ) (u : ℝ) :
    nyquistTest γ hγ u = (2:ℂ)*(sineKernel (2*u):ℂ)*inverse polynomialDensity (γ*u) := by
  unfold nyquistTest nyquistWeight
  rw [←inverse_eq_inverseWeight,inverse_window,inverse_box (by norm_num : (0:ℝ)<1),inverse_polynomialKernel]
  norm_num

theorem nyquistTest_zero {γ : ℝ} (hγ : 0<γ) : nyquistTest γ hγ 0 = 2 := by
  rw [nyquistTest_formula]
  simp [inverse_zero,integral_complex_ofReal,polynomial_mass]

theorem nyquistTest_norm {γ : ℝ} (hγ : 0<γ) (u : ℝ) : ‖nyquistTest γ hγ u‖≤2 := by
  rw [nyquistTest_formula,norm_mul,norm_mul]
  have hK := norm_inverse_kernel_le_one (polynomialKernel γ hγ) u
  rw [inverse_polynomialKernel] at hK
  norm_num only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
  exact (mul_le_of_le_one_right (by positivity) hK).trans (by linarith [abs_sineKernel_le_one (2*u)])

private theorem sin_half_error (u : ℝ) (k : ℤ) :
    |Real.sin (Real.pi*(2*u))| ≤ 2*Real.pi*|u-(k:ℝ)/2| := by
  have hz : |(-1:ℝ)^k|=1 := by rw [←Real.norm_eq_abs,norm_zpow];simp
  have h := Real.abs_sin_le_abs (x:=Real.pi*(2*u)-(k:ℝ)*Real.pi)
  rw [Real.sin_sub_int_mul_pi,abs_mul,hz,one_mul,
    show Real.pi*(2*u)-(k:ℝ)*Real.pi=2*Real.pi*(u-k/2) by ring,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)] at h
  exact h

theorem nyquistTest_near_half {γ δ u : ℝ} (hγ : 0<γ) (hd : δ≤1/16)
    {k : ℤ} (hk : k≠0) (hu : |u-(k:ℝ)/2|<δ) :
    ‖nyquistTest γ hγ u‖≤5*δ*min 1 (|γ*u|^2)⁻¹ := by
  have hk' : 1 ≤ |(k:ℝ)| := by exact_mod_cast (show 1≤|k| by have := abs_pos.mpr hk;omega)
  have ha : |(k:ℝ)|-|2*u|≤|(k:ℝ)-2*u| := by simpa only [Real.norm_eq_abs] using! norm_sub_norm_le (k:ℝ) (2*u)
  rw [show (k:ℝ)-2*u = -(2*(u-k/2)) by ring,abs_neg,abs_mul,abs_mul] at ha
  norm_num at ha
  have h0 : 7/16 ≤ |u| := by linarith
  have hne : u≠0 := abs_pos.mp (by linarith)
  have hb : 2*|sineKernel (2*u)| ≤ 5*δ := by
    rw [sineKernel_of_ne_zero (mul_ne_zero (by norm_num) hne),abs_div,abs_mul,
      abs_of_pos Real.pi_pos,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ)),←mul_div_assoc,div_le_iff₀ (by positivity)]
    have hsin := sin_half_error u k
    have hδ : 0<δ := lt_of_le_of_lt (abs_nonneg _) hu
    nlinarith only [hsin,mul_le_mul_of_nonneg_left hu.le (by positivity : 0≤2*Real.pi),
                    mul_nonneg (mul_nonneg Real.pi_pos.le hδ.le) (sub_nonneg.mpr h0),mul_nonneg Real.pi_pos.le hδ.le]
  rw [nyquistTest_formula,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  norm_num only [Complex.norm_ofNat]
  exact mul_le_mul hb (polynomial_inverse_decay (mul_ne_zero hγ.ne' hne)) (norm_nonneg _) (by linarith [abs_nonneg (u-(k:ℝ)/2)])

theorem nyquistTest_tail {γ u : ℝ} (hγ : 0<γ) (hu : u≠0) :
    ‖nyquistTest γ hγ u‖ ≤ (γ^2*|u|^3)⁻¹ := by
  have h := abs_sineKernel_mul_argument_le (2*u)
  rw [abs_mul,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : 0<(2:ℝ))] at h
  have hS : 2*|sineKernel (2*u)| ≤ |u|⁻¹ := by
    rw [←one_div,le_div_iff₀ (abs_pos.mpr hu)]
    nlinarith only [h,mul_nonneg (by linarith [Real.two_le_pi] : 0≤Real.pi-1)
      (mul_nonneg (abs_nonneg (sineKernel (2*u))) (abs_nonneg u))]
  rw [nyquistTest_formula,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  norm_num only [Complex.norm_ofNat]
  have hb := mul_le_mul hS ((polynomial_inverse_decay (mul_ne_zero hγ.ne' hu)).trans (min_le_right _ _))
    (norm_nonneg _) (inv_nonneg.mpr (abs_nonneg _))
  apply hb.trans_eq
  rw [abs_mul,abs_of_pos hγ]
  field_simp <;> ring

private theorem positive_half_mass {γ : ℝ} (K : Kernel γ) :
    (∫ y in Ioi (0:ℝ), K.density y) = 1/2 := by
  have h := integral_comp_abs (f:=K.density)
  have he (y : ℝ) : K.density |y|=K.density y := by
    rcases le_total 0 y with hp|hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn,K.even]
  simp only [he,K.mass] at h
  linarith

/-- On the two small edge intervals the actual frequency cutoff is at
least 9/20; only its density bound and even probability mass enter. -/
theorem nyquistWeight_edge_floor {γ : ℝ} (hγ : 0<γ) (hγ' : γ≤1/16) {x : ℝ} (hx : |x-1|≤γ/20) :
    9/20 ≤ nyquistWeight γ hγ x := by
  let K := polynomialKernel γ hγ
  let a := γ/20
  let f := K.density
  have ha : 0<a := by dsimp [a];positivity
  have hl : (∫ y in Ioc (0:ℝ) a, f y)≤1/20 := by
    calc
      _ ≤ ∫ _ in Ioc (0:ℝ) a, 1/γ := integral_mono K.integrable.integrableOn
        (integrableOn_const measure_Ioc_lt_top.ne) (fun y => polynomialKernel_sup hγ y)
      _ = _ := by simp [integral_const,measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal ha.le,a];field_simp <;> ring
  have hsum : (∫ y in Ioc (0:ℝ) a, f y)+(∫ y in Ioi a, f y)=1/2 := by
    rw [←setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi K.integrable.integrableOn K.integrable.integrableOn,
      Ioc_union_Ioi_eq_Ioi ha.le,positive_half_mass]
  have hcut : (∫ y in Ioi a, f y) ≤ nyquistWeight γ hγ x := by
    rw [nyquistWeight,window_apply,←integral_indicator measurableSet_Ioi]
    have hi : Integrable (fun y => box 1 (x-y)*K.density y) := by
      apply K.integrable.norm.mono'
      · have hm : Measurable (fun y : ℝ => box 1 (x-y)) := (measurable_const.indicator measurableSet_Icc).comp (measurable_const.sub measurable_id)
        exact hm.aestronglyMeasurable.mul K.integrable.aestronglyMeasurable
      · exact ae_of_all _ (fun y => by simp [Real.norm_eq_abs,abs_mul,abs_of_nonneg (box_nonneg _ _),abs_of_nonneg (K.nonneg _),mul_le_of_le_one_left (K.nonneg _) (box_le_one _ _)])
    apply integral_mono (K.integrable.indicator measurableSet_Ioi) hi
    intro y
    by_cases hy : y∈Ioi a
    · rw [indicator_of_mem hy]
      by_cases hz : K.density y=0
      · simp [f,hz]
      obtain ⟨_,hr⟩ := K.support hz
      have hp := abs_le.mp hx
      have hbox : x-y∈Icc (-1:ℝ) 1 := ⟨by linarith [hp.1],by change a<y at hy;dsimp [a] at hy;linarith [hp.2]⟩
      simp [f,box,hbox]
    · rw [indicator_of_notMem hy]
      exact mul_nonneg (box_nonneg _ _) (K.nonneg _)
  linarith

#print axioms nyquistTest_near_half
#print axioms nyquistTest_tail
#print axioms nyquistWeight_edge_floor
end Work2.W8
