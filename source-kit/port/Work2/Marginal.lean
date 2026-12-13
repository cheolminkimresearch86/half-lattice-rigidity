module

public import Work2.FourierTrace
public import Work2.FactorialSummability
public import Work2.ModulatedPoisson

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Integrating a planar Schwartz function along its second coordinate gives a
Schwartz function on the first. Its Fourier transform is the zero-frequency
section of the full Fourier transform, with the manuscript's 2π convention. -/
noncomputable section
open MeasureTheory Set SchwartzMap
open scoped FourierTransform Topology
namespace Work2.Model

def chartFourier {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) : SchwartzMap (Coordinates n) ℂ :=
  compCLMOfContinuousLinearEquiv ℂ (coordEquiv n).symm
    (fourierTransformCLM ℝ (compCLMOfContinuousLinearEquiv ℂ (coordEquiv n) F))

@[simp] theorem chartFourier_apply {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (ξ : Coordinates n) :
    chartFourier F ξ = fourier F ξ := by
  change 𝓕 (fun x : EuclideanCoordinates n => F (coordEquiv n x)) ((coordEquiv n).symm ξ) = _
  rw [coordinates_fourier, ContinuousLinearEquiv.apply_symm_apply]

def zeroSection : ℝ →L[ℝ] Coordinates 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => ![u,0]
      map_add' := by intro a b; ext i; fin_cases i <;> simp
      map_smul' := by intro t a; ext i; fin_cases i <;> simp }

theorem zeroSection_anti : AntilipschitzWith 1 zeroSection := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  simpa [zeroSection] using (dist_le_pi_dist (zeroSection x) (zeroSection y) (0 : Fin 2))

def marginalSpectrum (F : SchwartzMap (Coordinates 2) ℂ) : SchwartzMap ℝ ℂ :=
  compCLMOfAntilipschitz ℂ zeroSection.hasTemperateGrowth zeroSection_anti (chartFourier F)

theorem marginalSpectrum_apply (F : SchwartzMap (Coordinates 2) ℂ) (η : ℝ) :
    marginalSpectrum F η = fourier F ![η,0] := chartFourier_apply _ _

def planarMarginal (F : SchwartzMap (Coordinates 2) ℂ) : ℝ → ℂ :=
  fun u => ∫ a : ℝ, F ![u,a]

private theorem continuous_vecTwo {A : Type*} [TopologicalSpace A] {f g : A → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : A => (![f x,g x] : Coordinates 2)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> first | exact hf | exact hg

private theorem continuous_planarMarginal (F : SchwartzMap (Coordinates 2) ℂ) :
    Continuous (planarMarginal F) := by
  obtain ⟨K,hK,hF⟩ := schwartz_product_decay F 2
  apply continuous_of_dominated (bound := fun a : ℝ => K*(1+‖a‖)^(-(2:ℝ)))
  · intro u
    exact (F.continuous.comp (continuous_vecTwo continuous_const continuous_id)).aestronglyMeasurable
  · intro u
    filter_upwards with a
    have h := hF ![u,a]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Nat.cast_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg u] : (1:ℝ) ≤ 1+‖u‖) (by norm_num))) hK)
  · exact (integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=2) (by norm_num)).const_mul K
  · filter_upwards with a
    exact F.continuous.comp (continuous_vecTwo continuous_id continuous_const)

private theorem integrable_plane (F : SchwartzMap (Coordinates 2) ℂ) :
    Integrable (fun p : ℝ × ℝ => F ![p.1,p.2]) := by
  exact ((volume_preserving_finTwoArrow ℝ).symm _).integrable_comp F.integrable.aestronglyMeasurable |>.mpr F.integrable

theorem fourier_planarMarginal (F : SchwartzMap (Coordinates 2) ℂ) (η : ℝ) :
    𝓕 (planarMarginal F) η = marginalSpectrum F η := by
  let ph := fun u : ℝ => Complex.exp (((-2*Real.pi*u*η:ℝ):ℂ)*Complex.I)
  have hn (u : ℝ) : ‖ph u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let G := fun p : ℝ × ℝ => ph p.1 * F ![p.1,p.2]
  have hi : Integrable G := (integrable_plane F).norm.mono' (by
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul (by dsimp [ph]; fun_prop) (F.continuous.comp (continuous_vecTwo continuous_fst continuous_snd))) (ae_of_all _ fun p => by simp [G,norm_mul,hn])
  rw [marginalSpectrum_apply, fourier, ← ((volume_preserving_finTwoArrow ℝ).symm _).integral_comp']
  change _ = ∫ p : ℝ × ℝ, F ![p.1,p.2] * Complex.exp (((-2*Real.pi*∑ i, (![p.1,p.2]:Coordinates 2) i * (![η,0]:Coordinates 2) i : ℝ):ℂ)*Complex.I)
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,mul_zero,add_zero]
  have h := integral_prod G hi
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul,planarMarginal, ← integral_const_mul]
  convert h.symm using 1
  apply integral_congr_ae
  filter_upwards with p
  dsimp [G,ph]
  rw [mul_comm, mul_assoc (-2*Real.pi)]

theorem exists_planarMarginal (F : SchwartzMap (Coordinates 2) ℂ) :
    ∃ h : SchwartzMap ℝ ℂ, (∀ u, h u = planarMarginal F u) ∧
      (∀ η, fourierTransformCLM ℝ h η = fourier F ![η,0]) := by
  let h := (FourierTransform.fourierCLE ℝ (SchwartzMap _ _)).symm (marginalSpectrum F)
  have he : 𝓕 (planarMarginal F) = marginalSpectrum F := funext (fourier_planarMarginal F)
  have hi : Integrable (planarMarginal F) := (integrable_plane F).integral_prod_left
  have inv := (continuous_planarMarginal F).fourierInv_fourier_eq hi (he ▸ (marginalSpectrum F).integrable)
  rw [he] at inv
  refine ⟨h, fun u => ?_, fun η => ?_⟩
  · change 𝓕 (⇑(marginalSpectrum F)) (-u) = _
    rw [← Real.fourierInv_eq_fourier_neg,inv]
  have hf := congrArg (fun g : SchwartzMap ℝ ℂ => g η) ((FourierTransform.fourierCLE ℝ (SchwartzMap _ _)).apply_symm_apply (marginalSpectrum F))
  exact hf.trans (marginalSpectrum_apply F η)

#print axioms fourier_planarMarginal
#print axioms exists_planarMarginal
end Work2.Model
