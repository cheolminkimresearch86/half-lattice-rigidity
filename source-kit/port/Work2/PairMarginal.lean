module

public import Work2.FourierTrace
public import Work2.PairTest
public import Work2.FactorialSummability

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! The anchor marginal is a Schwartz test for every physical pair test.
Its Fourier transform is exactly the zero-sum slice of the original transform. -/
noncomputable section
open MeasureTheory SchwartzMap Set Filter
open scoped Topology FourierTransform
namespace Work2.Model

def anchorMarginal (F : SchwartzMap (Coordinates 2) ℂ) (u : ℝ) :=
  ∫ t : ℝ, F (pairChart (t,u))

private lemma chart_cont : Continuous pairChart := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.add continuous_snd

theorem anchorSection_bound (F : SchwartzMap (Coordinates 2) ℂ) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ t u : ℝ, ‖F (pairChart (t,u))‖ ≤ g t := by
  obtain ⟨K,hK,h⟩ := schwartz_product_decay F 2
  refine ⟨fun t => K * (1+‖t‖)^(-(2:ℝ)), (integrable_one_add_norm (by norm_num)).const_mul _, ?_⟩
  intro t u
  have hp := h (pairChart (t,u))
  simp only [Fin.prod_univ_two, pairChart_zero, pairChart_one, Nat.cast_ofNat] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [norm_nonneg (t+u)]) (by norm_num))) hK)

theorem anchorSection_integrable (F : SchwartzMap (Coordinates 2) ℂ) (u : ℝ) :
    Integrable (fun t : ℝ => F (pairChart (t,u))) := by
  obtain ⟨g,hg,h⟩ := anchorSection_bound F
  exact hg.mono' (F.continuous.comp (chart_cont.comp
    (continuous_id.prodMk continuous_const))).aestronglyMeasurable (ae_of_all _ fun t => h t u)

theorem anchorMarginal_continuous (F : SchwartzMap (Coordinates 2) ℂ) :
    Continuous (anchorMarginal F) := by
  obtain ⟨g,hg,h⟩ := anchorSection_bound F
  apply continuous_of_dominated (bound := g)
  · intro u
    exact (F.continuous.comp (chart_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · exact fun u => ae_of_all _ fun t => h t u
  · exact hg
  · exact ae_of_all _ fun _ => F.continuous.comp (chart_cont.comp (continuous_const.prodMk continuous_id))

private theorem chart_integrable (F : SchwartzMap (Coordinates 2) ℂ) :
    Integrable (fun z : ℝ × ℝ => F (pairChart z)) :=
  (pairChart_preserving.integrable_comp_emb pairChart.measurableEmbedding).mpr F.integrable

theorem anchorMarginal_integrable (F : SchwartzMap (Coordinates 2) ℂ) : Integrable (anchorMarginal F) :=
  (chart_integrable F).integral_prod_right

theorem fourier_anchorMarginal (F : SchwartzMap (Coordinates 2) ℂ) (ξ : ℝ) :
    𝓕 (anchorMarginal F) ξ = fourier F ![-ξ,ξ] := by
  let ph := fun u : ℝ => Complex.exp (((-2*Real.pi*u*ξ:ℝ):ℂ)*Complex.I)
  have hone (u : ℝ) : ‖ph u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let G := fun z : ℝ × ℝ => F (pairChart z)*ph z.2
  have hi : Integrable G := (chart_integrable F).norm.mono'
    ((F.continuous.comp chart_cont).mul (show Continuous (fun z : ℝ × ℝ => ph z.2) by dsimp [ph]; fun_prop)).aestronglyMeasurable
    (ae_of_all _ (fun z => by simp [G, norm_mul, hone]))
  rw [Real.fourier_real_eq_integral_exp_smul, fourier, ← pairChart_preserving.integral_comp pairChart.measurableEmbedding]
  calc
    _ = ∫ u : ℝ, ∫ t : ℝ, G (t,u) := by
      apply integral_congr_ae
      apply ae_of_all
      intro u
      change ph u * (∫ t : ℝ, F (pairChart (t,u))) = ∫ t : ℝ, F (pairChart (t,u))*ph u
      rw [integral_mul_const,mul_comm]
    _ = ∫ z : ℝ × ℝ, G z := (integral_prod_symm _ hi).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      dsimp only [G,ph]
      simp only [Fin.sum_univ_two, pairChart_zero,pairChart_one,Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      congr 3 <;> ring

def sliceCLM : ℝ →L[ℝ] Coordinates 2 :=
  ContinuousLinearMap.pi (fun i => if i=0 then -ContinuousLinearMap.id ℝ ℝ else ContinuousLinearMap.id ℝ ℝ)

private lemma slice_apply (x : ℝ) : sliceCLM x = ![-x,x] := by
  funext i; fin_cases i <;> simp [sliceCLM]

lemma anti_slice : AntilipschitzWith 1 sliceCLM := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  simpa [sliceCLM] using (dist_le_pi_dist (sliceCLM x) (sliceCLM y) (1 : Fin 2))

def marginalFrequency (F : SchwartzMap (Coordinates 2) ℂ) : SchwartzMap ℝ ℂ :=
  let T : SchwartzMap (EuclideanCoordinates 2) ℂ := compCLMOfContinuousLinearEquiv ℂ (coordEquiv 2) F
  let H : SchwartzMap (Coordinates 2) ℂ := compCLMOfContinuousLinearEquiv ℂ (coordEquiv 2).symm (fourierTransformCLM ℂ T)
  compCLMOfAntilipschitz ℂ sliceCLM.hasTemperateGrowth anti_slice H

private lemma marginalFrequency_apply (F : SchwartzMap (Coordinates 2) ℂ) (ξ : ℝ) :
    marginalFrequency F ξ = fourier F ![-ξ,ξ] := by
  change 𝓕 (fun x : EuclideanCoordinates 2 => F (coordEquiv 2 x)) ((coordEquiv 2).symm (sliceCLM ξ)) = _
  rw [coordinates_fourier, ContinuousLinearEquiv.apply_symm_apply, slice_apply]

def marginalTest (F : SchwartzMap (Coordinates 2) ℂ) : SchwartzMap ℝ ℂ :=
  (FourierTransform.fourierCLE ℂ (SchwartzMap _ _)).symm (marginalFrequency F)

@[simp] theorem marginalTest_apply (F : SchwartzMap (Coordinates 2) ℂ) (u : ℝ) :
    marginalTest F u = ∫ t : ℝ, F (pairChart (t,u)) := by
  have h : 𝓕 (anchorMarginal F) = marginalFrequency F := by
    funext ξ; rw [fourier_anchorMarginal, marginalFrequency_apply]
  have hi : Integrable (𝓕 (anchorMarginal F)) := h ▸ (marginalFrequency F).integrable
  change marginalTest F u = anchorMarginal F u
  rw [← congrFun ((anchorMarginal_continuous F).fourierInv_fourier_eq (anchorMarginal_integrable F) hi) u,
    h, marginalTest, FourierTransform.fourierCLE_symm_apply, SchwartzMap.fourierInv_coe]

theorem strict_marginalTest (F : SchwartzMap (Coordinates 2) ℂ) (hF : StrictTest F) :
    tsupport (fourierTransformCLM ℝ (marginalTest F)) ⊆ Ioo (-1) 1 := by
  obtain ⟨_,b,hb,h⟩ := (strictTest_iff_margin F).mp hF
  have he : (fourierTransformCLM ℝ (marginalTest F) : SchwartzMap ℝ ℂ) = marginalFrequency F :=
    (FourierTransform.fourierCLE ℂ (SchwartzMap _ _)).apply_symm_apply _
  rw [he]
  have hh : tsupport (marginalFrequency F) ⊆ Icc (-(b/2)) (b/2) := by
    apply closure_minimal _ isClosed_Icc
    intro ξ hξ
    have hξ' : ![-ξ,ξ] ∈ Function.support (fourier F) := by
      simpa only [Function.mem_support,marginalFrequency_apply] using hξ
    have hw := h _ (subset_closure hξ')
    simp only [bandwidth, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, abs_neg] at hw
    exact ⟨by linarith [neg_abs_le ξ], by linarith [le_abs_self ξ]⟩
  intro ξ hξ
  obtain ⟨h₁,h₂⟩ := hh hξ
  constructor <;> linarith

#print axioms fourier_anchorMarginal
#print axioms marginalTest_apply
#print axioms strict_marginalTest
end Work2.Model
