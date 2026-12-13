module

public import Work2.W8RobustDensity
public import Work2.PairMoment
public import Work2.TripleProduct
public import Work2.PairTest

@[expose] public section

/-! Every two- and three-label term in the quadratic variance of Appendix A. -/
noncomputable section
open MeasureTheory Set Filter
namespace Work2.W8
open Model

def weightedEdge (v f : ℝ → ℝ) (L : ℝ) (x y : ℝ) := v (x/L)*v (y/L)*f (y-x)

def weightedDiagram (d : PairDiagram) (v f : ℝ → ℝ) (L : ℝ) (x : Coordinates d.arity) :=
  weightedEdge v f L (x (d.slots 0)) (x (d.slots 1)) *
    weightedEdge v f L (x (d.slots 2)) (x (d.slots 3))

def diagramIntegral (d : PairDiagram) (v f : ℝ → ℝ) (L : ℝ) :=
  ∫ x : Coordinates d.arity, weightedDiagram d v f L x * sineDensity x

private def gap (chain rev : Bool) (u v : ℝ) :=
  let a := if chain then u else 0
  if rev then a-v else v-a

private def chart (c b : Bool) (x : Coordinates 3) : ℝ × (ℝ × ℝ) :=
  (x 0,x 1-x 0,gap c b (x 1-x 0) (x 2-x 0))

private theorem chart_preserving (c b : Bool) : MeasurePreserving (chart c b) volume volume := by
  have h : MeasurePreserving (fun p : ℝ × ℝ => (p.1, gap c b p.1 p.2)) volume volume := by
    apply (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := gap c b)
    · cases c <;> cases b <;> unfold Function.uncurry gap <;> simp <;> fun_prop
    · apply Eventually.of_forall
      intro a
      cases b
      · exact (measurePreserving_sub_right (volume : Measure ℝ) (if c then a else 0)).map_eq
      · exact (Measure.measurePreserving_sub_left (volume : Measure ℝ) (if c then a else 0)).map_eq
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod h).comp tripleCoordinates_preserving

private theorem weighted_bound {v f : ℝ → ℝ} {B L : ℝ} (hv : ∀ s, |v s| ≤ B)
    (x y z w : ℝ) {D : ℝ} (hD : |D|≤1) :
    |weightedEdge v f L x y * weightedEdge v f L z w * D| ≤
      |v (x/L)| * (|f (y-x)| * |f (w-z)|) * B^3 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hv 0)
  simp only [weightedEdge, abs_mul]
  calc
    _ ≤ |v (x/L)| * B*|f (y-x)| * (B*B*|f (w-z)|)*1 := by gcongr <;> first | apply hv | positivity
    _ = _ := by ring

private theorem three_chart_estimate {v f : ℝ → ℝ} (hvi : Integrable v) (hfi : Integrable f)
    {B L : ℝ} (hv : ∀ s, |v s|≤B) (hL : 0<L) (c b : Bool)
    (s t : Fin 3) (he : ∀ x : Coordinates 3, x t-x s = gap c b (x 1-x 0) (x 2-x 0)) :
    |∫ x : Coordinates 3, weightedEdge v f L (x 0) (x 1) * weightedEdge v f L (x s) (x t) * sineDensity x| ≤
      L*(∫ a, |v a|)*(∫ u, |f u|)^2*B^3 := by
  let H (z : ℝ × (ℝ×ℝ)) := |v (z.1/L)| * (|f z.2.1| * |f z.2.2|)*B^3
  have hi : Integrable H := by
    simpa only [Measure.volume_eq_prod] using
      ((hvi.abs.comp_div hL.ne').mul_prod (hfi.abs.mul_prod hfi.abs)).mul_const (B^3)
  have hc := chart_preserving c b
  rw [←Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, H (chart c b x) := by
      apply norm_integral_le_of_norm_le ((hc.integrable_comp hi.aestronglyMeasurable).mpr hi)
      apply ae_of_all; intro x
      simpa only [H,chart,Real.norm_eq_abs,he x] using!
        weighted_bound (L:=L) (f:=f) hv (x 0) (x 1) (x s) (x t) (abs_sineDensity_le_one x)
    _ = ∫ z, H z := by
      rw [←integral_map hc.measurable.aemeasurable (hc.map_eq.symm ▸ hi.aestronglyMeasurable),hc.map_eq]
    _ = _ := by
      unfold H
      rw [integral_mul_const,Measure.volume_eq_prod ℝ (ℝ×ℝ),integral_prod_mul (fun a : ℝ => |v (a/L)|)
        (fun p:ℝ×ℝ => |f p.1| * |f p.2|),Measure.volume_eq_prod ℝ ℝ,integral_prod_mul (fun u : ℝ => |f u|) (fun u : ℝ => |f u|),
        Measure.integral_comp_div (fun a => |v a|),abs_of_pos hL,smul_eq_mul]
      ring

theorem three_label_weighted {v f : ℝ → ℝ} (hvi : Integrable v) (hfi : Integrable f)
    {B L : ℝ} (hv : ∀ s, |v s|≤B) (hL : 0<L) (d : PairDiagram) (hd : d.arity = 3) :
    |diagramIntegral d v f L| ≤ L*(∫ a, |v a|)*(∫ u, |f u|)^2*B^3 := by
  cases d
  case disjoint | parallel | reversed => contradiction
  case sameStarts =>
    apply three_chart_estimate hvi hfi hv hL false false 0 2 (fun x => by simp [gap])
  case startEnd =>
    apply three_chart_estimate hvi hfi hv hL false true 2 0 (fun x => by simp [gap])
  case endStart =>
    apply three_chart_estimate hvi hfi hv hL true false 1 2 (fun x => by simp [gap])
  case sameEnds =>
    apply three_chart_estimate hvi hfi hv hL true true 2 1 (fun x => by simp [gap])

private theorem two_chart_estimate {v f : ℝ → ℝ} (hvi : Integrable v)
    (h2 : Integrable (fun t => (f t)^2)) (he : ∀ t, f (-t)=f t)
    {B L : ℝ} (hv : ∀ s, |v s|≤B) (hL : 0<L) (s t : Fin 2)
    (hst : ∀ x : Coordinates 2, f (x t-x s)=f (x 1-x 0)) :
    |∫ x : Coordinates 2, weightedEdge v f L (x 0) (x 1)*weightedEdge v f L (x s) (x t)*sineDensity x| ≤
      L*(∫ a, |v a|)*(∫ u, (f u)^2)*B^3 := by
  let H (z : ℝ×ℝ) := |v (z.1/L)| * (f z.2)^2*B^3
  have hi : Integrable H := by
    simpa only [Measure.volume_eq_prod] using! (((hvi.abs.comp_div hL.ne').mul_prod h2).mul_const (B^3))
  rw [←Real.norm_eq_abs,←pairChart_preserving.integral_comp pairChart.measurableEmbedding]
  calc
    _ ≤ ∫ z, H z := by
      apply norm_integral_le_of_norm_le hi
      apply ae_of_all; intro z
      have hb := weighted_bound (L:=L) (f:=f) hv ((pairChart z) 0) ((pairChart z) 1)
        ((pairChart z) s) ((pairChart z) t) (abs_sineDensity_le_one (pairChart z))
      rw [hst (pairChart z)] at hb
      simpa only [Real.norm_eq_abs,H,pairChart_zero,pairChart_one,add_sub_cancel_left,←sq,sq_abs] using! hb
    _ = _ := by
      unfold H
      rw [integral_mul_const,Measure.volume_eq_prod,integral_prod_mul (fun a : ℝ => |v (a/L)|)
        (fun u:ℝ => f u ^2),Measure.integral_comp_div (fun t => |v t|),abs_of_pos hL,smul_eq_mul]

theorem two_label_weighted {v f : ℝ → ℝ} (hvi : Integrable v)
    (h2 : Integrable (fun t => (f t)^2)) (he : ∀ t, f (-t)=f t)
    {B L : ℝ} (hv : ∀ s, |v s|≤B) (hL : 0<L) (d : PairDiagram) (hd : d.arity = 2) :
    |diagramIntegral d v f L| ≤ L*(∫ a, |v a|)*(∫ u, (f u)^2)*B^3 := by
  cases d
  case disjoint | sameStarts | endStart | startEnd | sameEnds => contradiction
  case parallel => exact two_chart_estimate hvi h2 he hv hL 0 1 (fun _ => rfl)
  case reversed =>
    exact two_chart_estimate hvi h2 he hv hL 1 0 (fun x => by rw [←neg_sub (x 1) (x 0),he])

#print axioms two_label_weighted
#print axioms three_label_weighted
end Work2.W8
