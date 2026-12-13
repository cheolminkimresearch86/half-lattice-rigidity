module

public import Work2.SquareTransfer
public import Work2.TripleProduct

@[expose] public section

/-! The four connected three-label overlap diagrams in the square of the pair
statistic are O(L) before the L⁻² normalization. Two independent gap coordinates
suffice for all four. The charts permit both orientations of the second gap. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Work2

private def gapEnd (chained reversed : Bool) (u v : ℝ) : ℝ :=
  let t := if chained then u else 0
  if reversed then t-v else v-t

private def tripleGapChart (chained reversed : Bool) (x : Model.Coordinates 3) : ℝ × (ℝ × ℝ) :=
  let u := x 1 - x 0
  (x 0,u,gapEnd chained reversed u (x 2-x 0))

private theorem tripleGapChart_preserving (c b : Bool) :
    MeasurePreserving (tripleGapChart c b) volume volume := by
  have h : MeasurePreserving (fun p : ℝ × ℝ => (p.1, gapEnd c b p.1 p.2)) volume volume := by
    apply (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := gapEnd c b)
    · cases c <;> cases b <;> unfold Function.uncurry gapEnd <;> simp <;> fun_prop
    · apply Eventually.of_forall
      intro a
      cases b
      · exact (measurePreserving_sub_right (volume : Measure ℝ) (if c then a else 0)).map_eq
      · exact (Measure.measurePreserving_sub_left (volume : Measure ℝ) (if c then a else 0)).map_eq
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod h).comp Model.tripleCoordinates_preserving

def tripleDiagramConstant (w f : SchwartzMap ℝ ℂ) : ℝ :=
  ((∫ a, ‖w a‖) * ((∫ u, ‖f u‖) * (∫ v, ‖f v‖))) * (SchwartzMap.seminorm ℝ 0 0 w * 6)

private theorem three_label_chart_bound (w f : SchwartzMap ℝ ℂ) {L : ℝ} (hL : 0<L)
    (c b : Bool) (j : Fin 3) (F : Model.Coordinates 3 → ℂ)
    (hF : ∀ x, F x = w (x 0/L) * f (x 1-x 0) * w (x j/L) *
      f (gapEnd c b (x 1-x 0) (x 2-x 0)) * (Model.sineDensity x : ℂ)) :
    ‖∫ x, F x‖ ≤ L * tripleDiagramConstant w f := by
  let B := SchwartzMap.seminorm ℝ 0 0 w
  let H := fun z : ℝ × (ℝ × ℝ) => (‖w (z.1/L)‖ * (‖f z.2.1‖ * ‖f z.2.2‖)) * (B*6)
  have hi : Integrable H := (((w.integrable.norm.comp_div hL.ne').mul_prod
    (f.integrable.norm.mul_prod f.integrable.norm)).mul_const (B*6))
  have hchart := tripleGapChart_preserving c b
  calc
    _ ≤ ∫ x, H (tripleGapChart c b x) := by
      apply norm_integral_le_of_norm_le ((hchart.integrable_comp hi.aestronglyMeasurable).mpr hi)
      filter_upwards with x
      have hd : |Model.sineDensity x| ≤ 6 := by
        exact (abs_sineGram_det_le x).trans (by norm_num [Nat.factorial])
      have hB : ‖w (x j/L)‖ ≤ B := SchwartzMap.norm_le_seminorm ℝ w _
      simp only [Function.comp_apply,hF,norm_mul,Complex.norm_real,Real.norm_eq_abs,H,tripleGapChart]
      calc
        _ ≤ ‖w (x 0/L)‖ * ‖f (x 1-x 0)‖ * B * ‖f (gapEnd c b (x 1-x 0) (x 2-x 0))‖ * 6 := by
          gcongr
        _ = _ := by ring
    _ = ∫ z, H z := by
      rw [← integral_map hchart.measurable.aemeasurable (hchart.map_eq.symm ▸ hi.aestronglyMeasurable), hchart.map_eq]
    _ = L * tripleDiagramConstant w f := by
      dsimp only [H]
      rw [integral_mul_const, Measure.volume_eq_prod ℝ (ℝ × ℝ), integral_prod_mul (fun a : ℝ => ‖w (a/L)‖) (fun p : ℝ × ℝ => ‖f p.1‖ * ‖f p.2‖), Measure.volume_eq_prod ℝ ℝ, integral_prod_mul (fun u : ℝ => ‖f u‖) (fun v : ℝ => ‖f v‖),Measure.integral_comp_div (fun a => ‖w a‖)]
      rw [abs_of_pos hL, smul_eq_mul]
      dsimp [tripleDiagramConstant,B]
      ring

theorem three_label_reference_bound (d : PairDiagram) (hd : d.arity = 3)
    (w f : SchwartzMap ℝ ℂ) {L : ℝ} (hL : 0<L) :
    ‖∫ x : Model.Coordinates d.arity, diagramWeight d L w f x * (Model.sineDensity x : ℂ)‖ ≤
      L * tripleDiagramConstant w f := by
  cases d
  case disjoint | parallel | reversed => contradiction
  case sameStarts =>
    apply three_label_chart_bound w f hL false false 0 _ _
    intro x
    simp [diagramWeight, PairDiagram.slots, gapEnd]
  case startEnd =>
    apply three_label_chart_bound w f hL false true 2 _ _
    intro x
    simp [diagramWeight, PairDiagram.slots, gapEnd]
  case endStart =>
    apply three_label_chart_bound w f hL true false 1 _ _
    intro x
    simp [diagramWeight, PairDiagram.slots, gapEnd]
  case sameEnds =>
    apply three_label_chart_bound w f hL true true 2 _ _
    intro x
    simp [diagramWeight, PairDiagram.slots, gapEnd]

theorem three_label_reference_limit (d : PairDiagram) (hd : d.arity = 3) (w f : SchwartzMap ℝ ℂ) :
    Tendsto (fun L : ℝ => ((L : ℂ)^2)⁻¹ *
      ∫ x : Model.Coordinates d.arity, diagramWeight d L w f x * (Model.sineDensity x : ℂ))
      atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun L : ℝ => L⁻¹ * tripleDiagramConstant w f)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    simp only [norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL]
    have h := mul_le_mul_of_nonneg_left (three_label_reference_bound d hd w f hL) (inv_nonneg.mpr (sq_nonneg L))
    convert h using 1
    field_simp <;> ring
  · simpa only [zero_mul] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).mul_const (tripleDiagramConstant w f)

#print axioms three_label_reference_bound
#print axioms three_label_reference_limit
end Work2
