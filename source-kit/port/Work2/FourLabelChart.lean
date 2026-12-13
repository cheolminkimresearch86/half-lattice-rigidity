module

public import Work2.SquareTest
public import Work2.Averages
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-! The Jacobian and coordinate indexing for the four-distinct-label contribution
to the second moment of Section 4. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Work2

private def groupFour : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ Model.Coordinates 4 :=
  (((MeasurableEquiv.finTwoArrow.symm.prodCongr MeasurableEquiv.finTwoArrow.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) finSumFinEquiv))

private theorem groupFour_preserving : MeasurePreserving groupFour volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).comp
  ((volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).comp
    (((volume_preserving_finTwoArrow ℝ).symm _).prod ((volume_preserving_finTwoArrow ℝ).symm _)))

private lemma groupFour_coords (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    groupFour z = ![z.1.1,z.1.2,z.2.1,z.2.2] := by
  funext i
  fin_cases i <;> rfl

private theorem edgePair_det (L : ℝ) (hL : L ≠ 0) :
    LinearMap.det ((edgePairCoords L hL).symm : Model.Coordinates 4 →ₗ[ℝ] Model.Coordinates 4) = L^2 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := !![L,0,0,0; L,1,0,0; 0,0,L,0; 0,0,L,1]
  have hm : LinearMap.toMatrix' ((edgePairCoords L hL).symm : Model.Coordinates 4 →ₗ[ℝ] Model.Coordinates 4) = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix'_apply,edgePairCoords,A,Pi.single_apply]
  rw [← LinearMap.det_toMatrix',hm]
  have hl : A.BlockTriangular OrderDual.toDual := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact (by decide : ¬ _) h |>.elim
  rw [Matrix.det_of_lowerTriangular A hl]
  simp [Matrix.diag,A,Fin.prod_univ_succ,pow_two]

private theorem rescaled_integral {L : ℝ} (hL : 0 < L) (F : Model.Coordinates 4 → ℝ) :
    (∫ x, F ((edgePairCoords L hL.ne').symm x)) = (∫ x, F x) / L^2 := by
  let e := (edgePairCoords L hL.ne').symm
  have hd := edgePair_det L hL.ne'
  have hne : LinearMap.det (e : Model.Coordinates 4 →ₗ[ℝ] Model.Coordinates 4) ≠ 0 := by
    rw [hd]; positivity
  have hm := Real.map_linearMap_volume_pi_eq_smul_volume_pi hne
  change Measure.map e.toHomeomorph.toMeasurableEquiv volume = _ at hm
  change (∫ x, F (e.toHomeomorph.toMeasurableEquiv x)) = _
  rw [← integral_map_equiv e.toHomeomorph.toMeasurableEquiv F,hm, integral_smul_measure, hd]
  rw [ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos (by positivity), smul_eq_mul,div_eq_inv_mul]

private theorem reindexed_density (L : ℝ) (hL : L ≠ 0) (z : (ℝ×ℝ)×(ℝ×ℝ)) :
    Model.sineDensity ((edgePairCoords L hL).symm (groupFour z)) =
      (sineGram (Sum.elim (edgeLocations z.1.2)
       (fun j => L*(z.2.1-z.1.1)+edgeLocations z.2.2 j))).det := by
  let M := sineGram ((edgePairCoords L hL).symm (groupFour z))
  change M.det = _
  rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) M]
  congr 1
  have e0 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (.inl 0) = 0 := rfl
  have e1 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (.inl 1) = 1 := rfl
  have e2 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (.inr 0) = 2 := rfl
  have e3 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (.inr 1) = 3 := rfl
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp [M,sineGram,edgePairCoords,groupFour_coords,edgeLocations,Matrix.submatrix,
      e0,e1,e2,e3,-sineKernel_neg] <;> congr 1 <;> ring

theorem four_label_chart_integral (w f : ℝ → ℝ) {L : ℝ} (hL : 0<L) :
    (∫ x : Model.Coordinates 4,
      (w (x 0/L)*f (x 1-x 0))*(w (x 2/L)*f (x 3-x 2))*Model.sineDensity x) / L^2 =
    ∫ z : (ℝ×ℝ)×(ℝ×ℝ), (w z.1.1*f z.1.2)*(w z.2.1*f z.2.2)*
      (sineGram (Sum.elim (edgeLocations z.1.2)
       (fun j => L*(z.2.1-z.1.1)+edgeLocations z.2.2 j))).det := by
  rw [← rescaled_integral hL, ← groupFour_preserving.integral_comp groupFour.measurableEmbedding]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only [Function.comp_apply]
  rw [reindexed_density]
  simp [edgePairCoords,groupFour_coords,hL.ne']

theorem four_label_original_integral_limit {w f : ℝ → ℝ} (hw : Integrable w)
    (hf : Integrable f) (h₁ : (∫ t, w t) = 1) :
    Tendsto (fun L : ℝ => (∫ x : Model.Coordinates 4,
      (w (x 0/L)*f (x 1-x 0))*(w (x 2/L)*f (x 3-x 2))*Model.sineDensity x) / L^2)
      atTop (𝓝 ((∫ u, f u * (1 - sineKernel u ^ 2)) ^ 2)) := by
  apply (four_distinct_integral_limit hw hf h₁).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  exact (four_label_chart_integral w f hL).symm

#print axioms Work2.four_label_chart_integral
#print axioms Work2.four_label_original_integral_limit

end Work2
