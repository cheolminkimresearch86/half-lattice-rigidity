module

public import Work2.SinePermutationIntegral
public import Work2.W8PositiveSine

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Bilinear sine covariance for two distinct complex test functions.
Pointwise in the common frequency support the triangle complement equals |u|. -/
noncomputable section
open MeasureTheory Set SchwartzMap
open scoped FourierTransform
namespace Work2.Arithmetic
open W8
private theorem mod_forward (g : ℝ→ℂ) (u : ℝ) :
    (∫ x, g x*modulation u x)=𝓕 (g : ℝ → ℂ) (-u) := by
  rw [Real.fourier_real_eq_integral_exp_smul]; apply integral_congr_ae;filter_upwards with x
  rw [smul_eq_mul,mul_comm];unfold modulation;congr 2;push_cast;ring
private theorem wave_minus (u x y : ℝ) :
    modulation u (y-x) = modulation (-u) x * modulation u y := by
  unfold modulation;rw [←Complex.exp_add];congr 1;push_cast;ring

theorem sine_pair_spectral (f g : SchwartzMap ℝ ℂ) :
    (∫ p : ℝ×ℝ, f p.1*g p.2*(sineKernel (p.2-p.1):ℂ)^2) =
    ∫ u : ℝ, (overlap 1 u:ℂ)*𝓕 (f : ℝ → ℂ) u*𝓕 (g : ℝ → ℂ) (-u) := by
  let D := fun (p : ℝ×ℝ) => f p.1*g p.2
  let w := fun (u : ℝ) => (overlap 1 u:ℂ)
  let e := fun (p : ℝ×ℝ) (u : ℝ) => modulation u (p.2-p.1)
  have hD : Integrable D := by simpa only [D,Measure.volume_eq_prod] using f.integrable.mul_prod g.integrable
  have hw : Integrable w := integrable_overlap_one.ofReal
  have hm : Continuous (fun z : (ℝ×ℝ)×ℝ => (D z.1*w z.2)*e z.1 z.2) := by
    dsimp [D,w,e,modulation,overlap];fun_prop
  have hi : Integrable (Function.uncurry (fun p u => (D p*w u)*e p u)) (volume.prod volume) := by
    apply (hD.norm.mul_prod hw.norm).mono' hm.aestronglyMeasurable
    exact ae_of_all _ (fun z => by change ‖(D z.1*w z.2)*modulation _ _‖≤_;simp only [norm_mul,norm_modulation,mul_one];rfl)
  have hprod (u : ℝ) : (∫ p : ℝ×ℝ, D p*e p u) = 𝓕 (f : ℝ → ℂ) u*𝓕 (g : ℝ → ℂ) (-u) := by
    have hh (p : ℝ×ℝ) : D p*e p u=(f p.1*modulation (-u) p.1)*(g p.2*modulation u p.2) := by
      dsimp [D,e];rw [wave_minus];ring
    simp_rw [hh]
    rw [Measure.volume_eq_prod ℝ ℝ,integral_prod_mul (fun t => f t*modulation (-u) t) (fun t => g t*modulation u t),mod_forward,mod_forward,neg_neg]
  simp_rw [←sine_square_inverse_triangle]
  change (∫ p, D p*(∫ u,w u*e p u))=_
  simp_rw [←integral_const_mul,←mul_assoc]
  rw [integral_integral_swap hi];apply integral_congr_ae;filter_upwards with u
  change (∫ p,(D p*w u)*e p u)=w u*_*_
  rw [mul_assoc,←hprod,←integral_const_mul];apply integral_congr_ae;filter_upwards with p;ring

private theorem diagonal_spectral (f g : SchwartzMap ℝ ℂ) :
    (∫ x,f x*g x)=∫ u,𝓕 (f : ℝ → ℂ) u*𝓕 (g : ℝ → ℂ) (-u) := by
  have hF : Integrable (𝓕 (f:ℝ→ℂ)) := (fourierTransformCLM ℝ f).integrable
  have hInv (x : ℝ) : f x=∫ u, 𝓕 (f : ℝ → ℂ) u*modulation u x := by
    have h := congrFun (f.continuous.fourierInv_fourier_eq f.integrable hF) x
    rw [←h,Real.fourierInv_eq_fourier_neg]
    rw [←mod_forward]
    apply integral_congr_ae;filter_upwards with u
    unfold modulation;rw [show 2*Real.pi*x*u=2*Real.pi*u*x by ring]
  have hG : Integrable (Function.uncurry (fun x u => (𝓕 (f : ℝ → ℂ) u*modulation u x)*g x)) (volume.prod volume) := by
    apply (g.integrable.norm.mul_prod hF.norm).mono' ?_ (ae_of_all _ (fun p => ?_))
    · have hc : Continuous (𝓕 (f:ℝ→ℂ)) := (fourierTransformCLM ℝ f).continuous
      apply Continuous.aestronglyMeasurable
      change Continuous (fun p : ℝ×ℝ => (𝓕 (f:ℝ→ℂ) p.2 * modulation p.2 p.1) * g p.1)
      exact ((hc.comp continuous_snd).mul (by unfold modulation;fun_prop)).mul (g.continuous.comp continuous_fst)
    · change ‖(𝓕 (f : ℝ → ℂ) p.2*modulation p.2 p.1)*g p.1‖≤_
      simp only [norm_mul,norm_modulation,mul_one];exact (mul_comm _ _).le
  calc
    _ = ∫ x, (∫ u, 𝓕 (f : ℝ → ℂ) u*modulation u x)*g x := integral_congr_ae (ae_of_all _ (fun x => congrArg (·*g x) (hInv x)))
    _ = ∫ u, ∫ x,(𝓕 (f : ℝ → ℂ) u*modulation u x)*g x := by simp_rw [←integral_mul_const];exact integral_integral_swap hG
    _ = _ := by apply integral_congr_ae;filter_upwards with u;rw [←mod_forward,←integral_const_mul];apply integral_congr_ae;filter_upwards with x;ring

theorem sine_mixed_pair {a b : ℝ} (hab : a+b<2) (f g : SchwartzMap ℝ ℂ)
    (hf : tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Icc (-a) a) (hg : tsupport (𝓕 (g : ℝ → ℂ)) ⊆ Icc (-b) b) :
    (∫ x,f x*g x)-(∫ p : ℝ×ℝ,f p.1*g p.2*(sineKernel (p.2-p.1):ℂ)^2) =
    ∫ u : ℝ, ((|u|:ℝ):ℂ)*𝓕 (f : ℝ → ℂ) u*𝓕 (g : ℝ → ℂ) (-u) := by
  have hc : Continuous (fun u : ℝ => 𝓕 (f : ℝ → ℂ) u*𝓕 (g : ℝ → ℂ) (-u)) :=
    (fourierTransformCLM ℝ f).continuous.mul ((fourierTransformCLM ℝ g).continuous.comp continuous_neg)
  have hv : HasCompactSupport (fun u : ℝ => 𝓕 (f : ℝ → ℂ) u*𝓕 (g : ℝ → ℂ) (-u)) :=
    (show HasCompactSupport (𝓕 (f:ℝ→ℂ)) from isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hf).mul_right
  have hu : Integrable (fun u : ℝ => 𝓕 (f : ℝ → ℂ) u*𝓕 (g : ℝ → ℂ) (-u)) := hc.integrable_of_hasCompactSupport hv
  have ht : Integrable (fun u : ℝ => (overlap 1 u:ℂ)*𝓕 (f : ℝ → ℂ) u*𝓕 (g : ℝ → ℂ) (-u)) := by
    simp_rw [mul_assoc]
    exact ((Complex.continuous_ofReal.comp (show Continuous (overlap 1) by unfold overlap;fun_prop)).mul hc).integrable_of_hasCompactSupport hv.mul_left
  rw [sine_pair_spectral,diagonal_spectral,←integral_sub hu ht]
  apply integral_congr_ae;filter_upwards with u
  by_cases h₁ : 𝓕 (f:ℝ→ℂ) u=0
  · simp [h₁]
  by_cases h₂ : 𝓕 (g:ℝ→ℂ) (-u)=0
  · simp [h₂]
  have h₃ := abs_le.mpr (hf (subset_tsupport _ h₁))
  have h₄ := abs_le.mpr (hg (subset_tsupport _ h₂))
  rw [abs_neg] at h₄
  have hz : 0≤1-|u| := by linarith
  simp only [overlap,max_eq_left hz,Complex.ofReal_sub,Complex.ofReal_one];ring
#print axioms sine_pair_spectral
#print axioms sine_mixed_pair
end Work2.Arithmetic
