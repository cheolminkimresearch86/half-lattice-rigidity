module

public import Work2.SquareTransfer

@[expose] public section

/-! Both two-label terms in Lemma 2 vanish. The pointwise bound in the
anchor/gap chart integrates to O(L), before normalizing by L². -/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Work2

private theorem two_label_limit (w f : SchwartzMap ℝ ℂ)
    (b v : ℝ → Model.Coordinates 2 → ℝ) :
    Tendsto (fun L : ℝ => (∫ x : Model.Coordinates 2,
      w (x 0/L) * f (x 1-x 0) * w (b L x) * f (v L x) * (Model.sineDensity x:ℂ)) /
      (L:ℂ)^2) atTop (𝓝 0) := by
  let W := (SchwartzMap.seminorm ℝ 0 0) w
  let F := (SchwartzMap.seminorm ℝ 0 0) f
  let K := W*F*2
  let C := (∫ t, ‖w t‖)*(∫ u, ‖f u‖)*K
  have bound (L : ℝ) (hL : 0 < L) :
      ‖∫ x : Model.Coordinates 2, w (x 0/L) * f (x 1-x 0) * w (b L x) * f (v L x) *
        (Model.sineDensity x:ℂ)‖ ≤ L*C := by
    rw [← Model.pairChart_preserving.integral_comp Model.pairChart.measurableEmbedding]
    let T := fun z : ℝ × ℝ => (‖w (z.1/L)‖ * ‖f z.2‖)*K
    have hT : Integrable T := ((w.integrable.norm.comp_div hL.ne').mul_prod f.integrable.norm).mul_const K
    calc
      _ ≤ ∫ z : ℝ × ℝ, T z := by
        apply norm_integral_le_of_norm_le hT
        refine Eventually.of_forall fun z => ?_
        simp only [Model.pairChart_zero, Model.pairChart_one, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_eq_abs]
        let x := Model.pairChart z
        have hd : |Model.sineDensity x| ≤ 2 := by
          exact (abs_sineGram_det_le x).trans (by norm_num [Nat.factorial])
        change ‖w (z.1/L)‖ * ‖f z.2‖ * ‖w (b L x)‖ * ‖f (v L x)‖ * |Model.sineDensity x| ≤ _
        dsimp only [T,K]
        simp only [mul_assoc]
        gcongr
        · exact w.norm_le_seminorm ℝ _
        · exact f.norm_le_seminorm ℝ _
      _ = L*C := by
        dsimp only [T,C]
        have he : (∫ z : ℝ × ℝ, ‖w (z.1/L)‖*‖f z.2‖) = (∫ t, ‖w (t/L)‖)*(∫ u, ‖f u‖) :=
          integral_prod_mul (fun t => ‖w (t/L)‖) (fun u => ‖f u‖)
        rw [integral_mul_const,he,
          Measure.integral_comp_div (fun t => ‖w t‖), abs_of_pos hL, smul_eq_mul]
        ring
  apply squeeze_zero_norm' (a := fun L : ℝ => C/L)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL.le]
    calc
      _ ≤ L*C/L^2 := div_le_div_of_nonneg_right (bound L hL) (sq_nonneg _)
      _ = _ := by field_simp <;> ring
  · exact tendsto_const_nhds.div_atTop tendsto_id

theorem parallel_integral_limit (w f : SchwartzMap ℝ ℂ) :
    Tendsto (fun L : ℝ => (∫ x : Model.Coordinates 2,
      diagramWeight .parallel L w f x * (Model.sineDensity x:ℂ)) / (L:ℂ)^2) atTop (𝓝 0) :=
  two_label_limit w f (fun L x => x 0/L) (fun _ x => x 1-x 0)

theorem reversed_integral_limit (w f : SchwartzMap ℝ ℂ) :
    Tendsto (fun L : ℝ => (∫ x : Model.Coordinates 2,
      diagramWeight .reversed L w f x * (Model.sineDensity x:ℂ)) / (L:ℂ)^2) atTop (𝓝 0) :=
  two_label_limit w f (fun L x => x 1/L) (fun _ x => x 0-x 1)

#print axioms parallel_integral_limit
#print axioms reversed_integral_limit
end Work2
