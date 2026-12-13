module

public import Work2.Dilate
public import Work2.PairQuadrature
public import Work2.TripleLimit

@[expose] public section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter SchwartzMap
open scoped Interval FourierTransform

namespace Work2

private theorem base_modulated (f : SchwartzMap ℝ ℂ)
    {δ t : ℝ} (hf : tsupport (fourierTransformCLM ℝ f) ⊆ Icc (-δ) δ) (ht : |t|+δ < 2) :
    (∑' k : ℤ, f ((k:ℝ)/2) * fourier k ((t/2:ℝ) : UnitAddCircle)) =
      2 * fourierTransformCLM ℝ f (-t) := by
  let g : SchwartzMap ℝ ℂ := (FourierTransform.fourierCLE ℝ (SchwartzMap _ _)).symm (dilateHalf f)
  have hforward (k : ℤ) : fourierTransformCLM ℝ g k = f ((k:ℝ)/2) := by
    have he : FourierTransform.fourierCLE ℝ (SchwartzMap _ _) g = dilateHalf f := (FourierTransform.fourierCLE ℝ (SchwartzMap _ _)).apply_symm_apply _
    exact (congrArg (fun F : SchwartzMap ℝ ℂ => F k) he).trans (dilateHalf_apply _ _)
  have hg (u : ℝ) : g u = 2 * fourierTransformCLM ℝ f (2*(-u)) := by
    change fourierTransformCLM ℝ (dilateHalf f) (-u) = _
    exact fourier_dilateHalf _ _
  have h := g.tsum_eq_tsum_fourier (t/2)
  change (∑' k : ℤ, g (t/2 + k)) = ∑' k : ℤ, fourierTransformCLM ℝ g k * fourier k (↑(t/2:ℝ) : UnitAddCircle) at h
  simp_rw [hforward] at h
  rw [← h, tsum_eq_single 0]
  · rw [hg]; congr 2; push_cast; ring
  · intro k hk
    rw [hg]
    apply mul_eq_zero_of_right
    apply image_eq_zero_of_notMem_tsupport
    intro hbad
    obtain ⟨hl,hr⟩ := hf hbad
    have ht₁ := neg_abs_le t
    have ht₂ := le_abs_self t
    have hk₁ : (-1:ℝ) < k := by linarith
    have hk₂ : (k:ℝ) < 1 := by linarith
    have h₁ : (-1:ℤ) < k := by exact_mod_cast hk₁
    have h₂ : k < (1:ℤ) := by exact_mod_cast hk₂
    omega

/-- Same formula written directly as the equality of the grid sum and the
physical-space integral of the modulated function. -/
private theorem base_wave_sampling (f : SchwartzMap ℝ ℂ)
    {δ t : ℝ} (hf : tsupport (fourierTransformCLM ℝ f) ⊆ Icc (-δ) δ) (ht : |t|+δ < 2) :
    (∑' k : ℤ, f ((k:ℝ)/2) * Complex.exp (((2*Real.pi*t*((k:ℝ)/2):ℝ):ℂ)*Complex.I)) =
      2 * ∫ x : ℝ, f x * Complex.exp (((2*Real.pi*t*x:ℝ):ℂ)*Complex.I) := by
  have he (k : ℤ) : fourier k ((t/2:ℝ) : UnitAddCircle) =
      Complex.exp (((2*Real.pi*t*((k:ℝ)/2):ℝ):ℂ)*Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast; ring
  have h := base_modulated f hf ht
  simp_rw [he] at h
  rw [h, fourierTransformCLM_apply, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast; ring


abbrev AffineFactors := List (ℝ × ℝ)

noncomputable def sincFactors : AffineFactors → ℝ → ℂ
  | [], _ => 1
  | (a,b)::L,x => (sineKernel (a*x+b):ℂ) * sincFactors L x

noncomputable def sincWidth : AffineFactors → ℝ
  | [] => 0
  | (a,_)::L => |a|/2 + sincWidth L

theorem factors_norm_le (L : AffineFactors) (x : ℝ) : ‖sincFactors L x‖ ≤ 1 := by
  induction L with
  | nil => simp [sincFactors]
  | cons ab L h =>
    rcases ab with ⟨a,b⟩
    rw [sincFactors, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_one₀ (abs_sineKernel_le_one _) (norm_nonneg _) h

theorem factors_continuous (L : AffineFactors) : Continuous (sincFactors L) := by
  induction L with
  | nil => exact continuous_const
  | cons ab L ih =>
    rcases ab with ⟨a,b⟩
    dsimp only [sincFactors]
    fun_prop

private noncomputable def cell : Measure ℝ := volume.restrict (Ioc (-(1/2)) (1/2))
private instance : IsFiniteMeasure cell := by constructor; simp [cell,Real.volume_Ioc]
private theorem ae_cell : ∀ᵐ q ∂cell, |q| ≤ 1/2 := by
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc :
    MeasurableSet (Ioc (-(1/2):ℝ) (1/2)))] with q hq
  exact abs_le.mpr ⟨hq.1.le,hq.2⟩

private theorem insert_sinc (a b t x : ℝ) :
    modulation t x * (sineKernel (a*x+b) : ℂ) =
    ∫ q, modulation q b * modulation (t+q*a) x ∂cell := by
  rw [sineKernel_eq_intervalIntegral, intervalIntegral.integral_of_le (by norm_num :
    (-(1/2):ℝ) ≤ 1/2)]
  unfold cell
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  dsimp only
  unfold modulation
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Half-grid sampling of a Schwartz envelope times any finite list of affine sinc
factors. Each affine sinc consumes exactly half its absolute slope in bandwidth. -/
theorem poisson_affine_sinc (f : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hf : tsupport (fourierTransformCLM ℝ f) ⊆ Icc (-δ) δ) (L : AffineFactors)
    (t : ℝ) (hwidth : |t| + δ + sincWidth L < 2) :
    (∑' j : ℤ, f ((j:ℝ)/2) * modulation t ((j:ℝ)/2) * sincFactors L ((j:ℝ)/2)) =
      2 * ∫ x, f x * modulation t x * sincFactors L x := by
  induction L generalizing t with
  | nil =>
    have hw : |t|+δ < 2 := by simpa only [sincWidth, add_zero] using hwidth
    simpa only [sincFactors, mul_one, modulation] using base_wave_sampling f (t:=t) hf hw
  | cons ab L ih =>
    rcases ab with ⟨a,b⟩
    let G (q x : ℝ) := modulation q b * (f x * modulation (t+q*a) x * sincFactors L x)
    have hmeas : Measurable (Function.uncurry G) := by
      have hL := (factors_continuous L).measurable
      unfold Function.uncurry G modulation; fun_prop
    have hbound (q x : ℝ) : ‖G q x‖ ≤ ‖f x‖ := by
      simp only [G,norm_mul,norm_modulation,one_mul,mul_one]
      exact mul_le_of_le_one_right (norm_nonneg _) (factors_norm_le _ _)
    have hprod : Integrable (Function.uncurry G) (cell.prod volume) :=
      ((integrable_const (1:ℝ) (μ:=cell)).mul_prod f.integrable.norm).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun p => by simpa [Function.uncurry] using hbound p.1 p.2)
    have hpt (x : ℝ) : Integrable (fun q => G q x) cell :=
      (integrable_const ‖f x‖).mono' (hmeas.comp measurable_prodMk_right).aestronglyMeasurable
        (ae_of_all _ fun q => hbound q x)
    have hsum : Summable (fun j : ℤ => ∫ q, ‖G q ((j:ℝ)/2)‖ ∂cell) := by
      apply Summable.of_norm_bounded ((summable_half_samples f).norm.mul_left (cell.real Set.univ))
      intro j
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      calc
        _ ≤ ∫ _ : ℝ, ‖f ((j:ℝ)/2)‖ ∂cell := integral_mono (hpt _).norm (integrable_const _) (fun q => hbound q _)
        _ = _ := by simp [integral_const,smul_eq_mul]
    have hex (x : ℝ) : f x * modulation t x * sincFactors ((a,b)::L) x = ∫ q, G q x ∂cell := by
      rw [sincFactors]
      calc
        _ = f x * (modulation t x * (sineKernel (a*x+b):ℂ)) * sincFactors L x := by ring
        _ = _ := by
          rw [insert_sinc, ← integral_const_mul, ← integral_mul_const]
          apply integral_congr_ae
          exact ae_of_all _ fun q => by dsimp [G]; ring
    simp_rw [hex]
    rw [integral_tsum_of_summable_integral_norm (fun j => hpt _) hsum, ← integral_integral_swap hprod,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_cell] with q hq
    have hq' : |t+q*a| + δ + sincWidth L < 2 := by
      have hmul := mul_le_mul_of_nonneg_right hq (abs_nonneg a)
      have hh := abs_add_le t (q*a)
      rw [abs_mul] at hh
      simp only [sincWidth] at hwidth
      linarith
    simp only [G, tsum_mul_left, integral_const_mul, ih _ hq']
    ring

#print axioms Work2.poisson_affine_sinc

end Work2
