module

public import Work2.Marginal
public import Work2.TripleProduct
public import Work2.StrictPlanarCubature

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Full three-variable Schwartz tests admit an anchored planar marginal.
The strict hexagonal Fourier bound supplies a single margin on each of the
two free frequencies. This permits the physical sine-reference cubature. -/
noncomputable section
open MeasureTheory SchwartzMap Set Filter
open scoped FourierTransform Topology
namespace Work2.Model

private def tripleChart : ℝ × Coordinates 2 ≃ᵐ Coordinates 3 :=
  ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow).trans
    tripleCoordinates.symm.toHomeomorph.toMeasurableEquiv

private theorem tripleChart_apply (z : ℝ × Coordinates 2) :
    tripleChart z = ![z.1,z.1+z.2 0,z.1+z.2 1] := rfl

private theorem tripleChart_cont : Continuous tripleChart := by
  apply continuous_pi
  intro i; fin_cases i <;> simp [tripleChart_apply] <;> fun_prop

private theorem tripleChart_preserving : MeasurePreserving tripleChart volume volume :=
  (tripleCoordinates_preserving.symm tripleCoordinates.toHomeomorph.toMeasurableEquiv).comp
    ((MeasurePreserving.id (volume:Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ))

def tripleMarginal (F : SchwartzMap (Coordinates 3) ℂ) (u : Coordinates 2) : ℂ :=
  ∫ t : ℝ, F ![t,t+u 0,t+u 1]

private theorem tripleMarginal_cont (F : SchwartzMap (Coordinates 3) ℂ) : Continuous (tripleMarginal F) := by
  obtain ⟨K,hK,h⟩ := schwartz_product_decay F 2
  change Continuous (fun u : Coordinates 2 => ∫ t : ℝ, F (tripleChart (t,u)))
  apply continuous_of_dominated (bound := fun t : ℝ => K * (1+‖t‖)^(-(2:ℝ)))
  · intro u
    exact (F.continuous.comp (tripleChart_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · intro u
    apply ae_of_all
    intro t
    have hh := h (tripleChart (t,u))
    simp only [Fin.prod_univ_three,tripleChart_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons, Nat.cast_ofNat] at hh
    have le1 (a : ℝ) : (1+‖a‖)^(-(2:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg a]) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (by positivity) (le1 _)).trans
        (mul_le_of_le_one_right (by positivity) (le1 _))) hK)
  · exact (integrable_one_add_norm (μ:=volume) (E:=ℝ) (r:=2) (by norm_num)).const_mul K
  · exact ae_of_all _ fun _ => F.continuous.comp (tripleChart_cont.comp (continuous_const.prodMk continuous_id))

private theorem integrable_chart (F : SchwartzMap (Coordinates 3) ℂ) :
    Integrable (fun z : ℝ × Coordinates 2 => F (tripleChart z)) :=
  (tripleChart_preserving.integrable_comp_emb tripleChart.measurableEmbedding).mpr F.integrable

/-- The Fourier transform of the physical marginal is the exact zero-sum slice. -/
theorem fourier_tripleMarginal (F : SchwartzMap (Coordinates 3) ℂ) (η : Coordinates 2) :
    fourier (tripleMarginal F) η = fourier F ![-(η 0+η 1),η 0,η 1] := by
  let ph := fun u : Coordinates 2 => Complex.exp (((-2*Real.pi*(∑ i, u i*η i):ℝ):ℂ)*Complex.I)
  have hphase (u : Coordinates 2) : ‖ph u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let G := fun z : ℝ × Coordinates 2 => F (tripleChart z)*ph z.2
  have hi : Integrable G := (integrable_chart F).norm.mono'
    ((F.continuous.comp tripleChart_cont).mul (show Continuous (fun z : ℝ × Coordinates 2 => ph z.2) by
      dsimp [ph]; fun_prop)).aestronglyMeasurable (ae_of_all _ (fun z => by simp [G,norm_mul,hphase]))
  rw [fourier, fourier, ← tripleChart_preserving.integral_comp tripleChart.measurableEmbedding]
  calc
    _ = ∫ u : Coordinates 2, ∫ t : ℝ, G (t,u) := by
      apply integral_congr_ae
      apply ae_of_all
      intro u
      change (∫ t : ℝ, F (tripleChart (t,u)))*ph u = ∫ t : ℝ, F (tripleChart (t,u))*ph u
      rw [integral_mul_const]
    _ = ∫ z : ℝ × Coordinates 2, G z := (integral_prod_symm _ hi).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      dsimp only [G,ph]
      simp only [tripleChart_apply,Fin.sum_univ_three, Fin.sum_univ_two,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons]
      congr 4 <;> simp [Matrix.vecHead,Matrix.vecTail] <;> ring <;> simp

private def zeroSum : Coordinates 2 →L[ℝ] Coordinates 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => ![-(u 0+u 1),u 0,u 1]
      map_add' := by intro a b; ext i; fin_cases i <;> simp <;> ring
      map_smul' := by intro t a; ext i; fin_cases i <;> simp <;> ring }

private theorem zeroSum_anti : AntilipschitzWith 1 zeroSum := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  rw [NNReal.coe_one,one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i; fin_cases i
  · exact dist_le_pi_dist (zeroSum x) (zeroSum y) (1:Fin 3)
  · exact dist_le_pi_dist (zeroSum x) (zeroSum y) (2:Fin 3)

theorem exists_tripleMarginal (F : SchwartzMap (Coordinates 3) ℂ) :
    ∃ T : SchwartzMap (Coordinates 2) ℂ,
      (∀ u, T u = tripleMarginal F u) ∧
      (∀ η, fourier T η = fourier F ![-(η 0+η 1),η 0,η 1]) := by
  let H := compCLMOfAntilipschitz ℂ zeroSum.hasTemperateGrowth zeroSum_anti (chartFourier F)
  let B := compCLMOfContinuousLinearEquiv ℂ (coordEquiv 2) H
  let U := (FourierTransform.fourierCLE ℂ (SchwartzMap _ _)).symm B
  let m := fun x : EuclideanCoordinates 2 => tripleMarginal F (coordEquiv 2 x)
  have hm : Continuous m := (tripleMarginal_cont F).comp (coordEquiv 2).continuous
  have hmI : Integrable m := ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).integrable_comp_emb
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm).measurableEmbedding).mpr (integrable_chart F).integral_prod_right
  have hh (η : Coordinates 2) : H η = fourier F ![-(η 0+η 1),η 0,η 1] := chartFourier_apply F (zeroSum η)
  have he : 𝓕 m = B := by
    funext x
    rw [show 𝓕 m x = fourier (tripleMarginal F) (coordEquiv 2 x) from coordinates_fourier _ _,
      fourier_tripleMarginal, ← hh]
    rfl
  have hm' : (U : EuclideanCoordinates 2 → ℂ) = m := by
    rw [show (U : EuclideanCoordinates 2 → ℂ) = 𝓕⁻ (B : EuclideanCoordinates 2 → ℂ) from SchwartzMap.fourierInv_coe B,
      ← he, hm.fourierInv_fourier_eq hmI (he ▸ B.integrable)]
  let T := compCLMOfContinuousLinearEquiv ℂ (coordEquiv 2).symm U
  have ht (u : Coordinates 2) : T u = tripleMarginal F u := by
    change U ((coordEquiv 2).symm u) = _
    rw [hm']; exact congrArg (tripleMarginal F) ((coordEquiv 2).apply_symm_apply u)
  refine ⟨T, ht, fun η => ?_⟩
  rw [show (T : Coordinates 2 → ℂ) = tripleMarginal F from funext ht, fourier_tripleMarginal]

theorem strict_tripleMarginal {F : SchwartzMap (Coordinates 3) ℂ} (hF : StrictTest F)
    {T : SchwartzMap (Coordinates 2) ℂ}
    (ht : ∀ η, fourier T η = fourier F ![-(η 0+η 1),η 0,η 1]) :
    ∃ δ : ℝ, δ<1 ∧ IsCompact (tsupport (fourier T)) ∧
      ∀ ξ ∈ tsupport (fourier T), ∀ i, |ξ i| ≤ δ := by
  obtain ⟨_,b,hb,h⟩ := (strictTest_iff_margin F).mp hF
  let K := univ.pi (fun _ : Fin 2 => Icc (-(b/2)) (b/2))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hs : tsupport (fourier T) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro ξ hξ
    have hξ' : ![-(ξ 0+ξ 1),ξ 0,ξ 1] ∈ Function.support (fourier F) := by
      simpa only [Function.mem_support,ht] using hξ
    have H := h _ (subset_closure hξ')
    simp [bandwidth,Fin.sum_univ_three] at H
    rw [show -ξ 1 + -ξ 0 = -(ξ 0+ξ 1) by ring, abs_neg] at H
    intro i _
    have ha : |ξ 0| ≤ |ξ 0+ξ 1|+|ξ 1| := by
      simpa only [add_sub_cancel_right] using abs_sub (ξ 0+ξ 1) (ξ 1)
    have hb' : |ξ 1| ≤ |ξ 0+ξ 1|+|ξ 0| := by
      simpa only [add_sub_cancel_left] using abs_sub (ξ 0+ξ 1) (ξ 0)
    fin_cases i
    · exact abs_le.mp (show |ξ 0| ≤ b/2 by linarith)
    · exact abs_le.mp (show |ξ 1| ≤ b/2 by linarith)
  exact ⟨b/2,by linarith,hK.of_isClosed_subset (isClosed_tsupport _) hs,
    fun ξ hξ i => abs_le.mpr (hs hξ i (Set.mem_univ _))⟩

theorem physical_triple_reference (F : SchwartzMap (Coordinates 3) ℂ) (hF : StrictTest F) :
    (∫ x, F x * (sineDensity x:ℂ)) =
      (1/4:ℂ) * ∑' k : ℤ × ℤ, (∫ t : ℝ, F ![t,t+(k.1:ℝ)/2,t+(k.2:ℝ)/2]) *
        referenceThree (((k.1:ℝ)/2),((k.2:ℝ)/2)) := by
  obtain ⟨T,hT,hfreq⟩ := exists_tripleMarginal F
  obtain ⟨δ,hδ,hK,hw⟩ := strict_tripleMarginal hF hfreq
  have he := Work2.sine_det_planar T hδ hK hw
  simp_rw [hT] at he
  change _ = (1/4:ℂ) * ∑' k : ℤ × ℤ, tripleMarginal F ![(k.1:ℝ)/2,(k.2:ℝ)/2] * (referenceThree (((k.1:ℝ)/2),((k.2:ℝ)/2)):ℂ)
  rw [← he, ← tripleChart_preserving.integral_comp tripleChart.measurableEmbedding]
  let G := fun z : ℝ × Coordinates 2 => F (tripleChart z) * (referenceThree (z.2 0,z.2 1):ℂ)
  have hi : Integrable G := ((integrable_chart F).norm.mul_const 6).mono'
    ((F.continuous.comp tripleChart_cont).measurable.mul (Complex.continuous_ofReal.measurable.comp
      (referenceThree_measurable.comp (((measurable_pi_apply 0).comp measurable_snd).prodMk ((measurable_pi_apply 1).comp measurable_snd))))).aestronglyMeasurable
    (ae_of_all _ (fun z => by
      simp only [G,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_referenceThree_le _) (norm_nonneg _)))
  calc
    _ = ∫ z : ℝ × Coordinates 2, G z := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      change F (tripleChart z) * _ = F (tripleChart z) * _
      congr 2
      change sineDensity ![z.1,z.1+z.2 0,z.1+z.2 1] = sineDensity ![0,z.2 0,z.2 1]
      unfold sineDensity
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
    _ = ∫ u : Coordinates 2, tripleMarginal F u * (referenceThree (u 0,u 1):ℂ) := by
      have H := integral_prod_symm G hi
      change (∫ z : ℝ × Coordinates 2, G z ∂volume.prod volume) = _
      rw [H]
      apply integral_congr_ae
      apply ae_of_all
      intro u
      change (∫ t : ℝ, F (tripleChart (t,u)) * (referenceThree (u 0,u 1):ℂ)) = (∫ t : ℝ, F (tripleChart (t,u))) * (referenceThree (u 0,u 1):ℂ)
      rw [integral_mul_const]
    _ = _ := by
      apply ((volume_preserving_finTwoArrow ℝ).symm _).integral_comp' _ |>.symm

#print axioms fourier_tripleMarginal
#print axioms exists_tripleMarginal
#print axioms strict_tripleMarginal
#print axioms physical_triple_reference
end Work2.Model
