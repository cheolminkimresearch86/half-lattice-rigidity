module

public import Work2.PairTest
public import Work2.W8RobustVariance
public import Work2.W8RobustDensity
public import Work2.FourLabelChart

@[expose] public section

/-! Jacobians, absolute integrability and the four-point contribution
minus the square of the reference mean, in the original coordinates. -/
noncomputable section
open MeasureTheory Set
namespace Work2.W8
open Model

private abbrev Plane := ℝ × ℝ
private abbrev P4 := Plane × Plane

private def chart : P4 ≃ᵐ Coordinates 4 :=
  ((pairChart.prodCongr pairChart).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) finSumFinEquiv)

private theorem chart_preserving : MeasurePreserving chart volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).comp
    ((volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).comp
      (pairChart_preserving.prod pairChart_preserving))

private theorem chart_vec (z : P4) : chart z = ![z.1.1,z.1.1+z.1.2,z.2.1,z.2.1+z.2.2] := by
  funext i; fin_cases i <;> rfl

def edgeWeight (v f : ℝ → ℝ) (L a b : ℝ) := v (a/L)*v (b/L)*f (b-a)

set_option backward.isDefEq.respectTransparency false in
private theorem pairRho (z : Plane) : sineDensity (pairChart z) = 1-sineKernel z.2^2 := by
  unfold sineDensity; rw [Matrix.det_fin_two]; simp [show z.1-(z.1+z.2) = -z.2 by ring,sq]

private def edgeGap (v f : ℝ → ℝ) (L : ℝ) (z : Plane) :=
  v (z.1/L)*v ((z.1+z.2)/L)*f z.2

private lemma measurable_edgeGap {v f : ℝ → ℝ} (mv : Measurable v) (mf : Measurable f) (L : ℝ) :
    Measurable (edgeGap v f L) := by unfold edgeGap; fun_prop

private lemma integrable_edgeGap {v f : ℝ → ℝ} (mv : Measurable v) (mf : Measurable f)
    (iv : Integrable v) (if' : Integrable f) {B L : ℝ} (hb : ∀ a, |v a|≤B) (hL : 0<L) :
    Integrable (edgeGap v f L) := by
  apply (((iv.abs.comp_div hL.ne').mul_prod if'.abs).mul_const B).mono' (measurable_edgeGap mv mf L).aestronglyMeasurable
  filter_upwards with z
  simp only [edgeGap,Real.norm_eq_abs,abs_mul]
  calc
    _ ≤ |v (z.1/L)| * B * |f z.2| := by gcongr; apply hb
    _ = _ := by ring

private def refPairGap (v f : ℝ → ℝ) (L : ℝ) (z : Plane) :=
  edgeGap v f L z * sineDensity (pairChart z)

private theorem integral_pair_edge (v f : ℝ → ℝ) (L : ℝ) :
    (∫ x : Coordinates 2, edgeWeight v f L (x 0) (x 1)*sineDensity x) =
      ∫ z : Plane, refPairGap v f L z := by
  rw [←pairChart_preserving.integral_comp pairChart.measurableEmbedding]
  simp only [refPairGap,edgeGap,edgeWeight,pairChart_zero,pairChart_one,add_sub_cancel_left]

private theorem meas_density {n} : Measurable (@sineDensity n) :=
  sineGram_det_measurable (fun i => measurable_pi_apply i)

private lemma integrable_bounded_factor {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g r : α → ℝ} (hg : Integrable g μ) (mr : Measurable r) (hr : ∀ x, |r x|≤1) :
    Integrable (fun x => g x*r x) μ := by
  refine hg.norm.mono' (hg.1.mul mr.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul,Real.norm_eq_abs (r x)]
  exact mul_le_of_le_one_right (norm_nonneg _) (hr x)

/-- Centered four-distinct-label contribution with both endpoints weighted,
at any positive scale. The Jacobian one, Fubini and the square of the actual
two-label mean are included. -/
theorem four_distinct_raw_variance (v f : ℝ → ℝ) (mv : Measurable v) (mf : Measurable f)
    (iv : Integrable v) (if' : Integrable f) {B L : ℝ} (hb : ∀ a, |v a|≤B) (hL : 0<L) :
    |(∫ x : Coordinates 4, (edgeWeight v f L (x 0) (x 1)*edgeWeight v f L (x 2) (x 3))*sineDensity x)/L^2 -
      ((∫ x : Coordinates 2, edgeWeight v f L (x 0) (x 1)*sineDensity x)/L)^2| ≤
      16*B^3/L*(∫ a, |v a|)*(∫ u, |f u|)^2 := by
  let g := edgeGap v f L
  let y := refPairGap v f L
  let H (z : P4) := (g z.1*g z.2)*sineDensity (chart z)
  let P (z : P4) := y z.1*y z.2
  let T (z : P4) := H z-P z
  have ig : Integrable g := integrable_edgeGap mv mf iv if' hb hL
  have iH : Integrable H := integrable_bounded_factor (ig.mul_prod ig)
    (meas_density.comp chart.measurable) (fun z => abs_sineDensity_le_one _)
  have iy : Integrable y := integrable_bounded_factor ig (meas_density.comp pairChart.measurable) (fun z=>abs_sineDensity_le_one _)
  have iP : Integrable P := iy.mul_prod iy
  have iT : Integrable T := iH.sub iP
  have h4 : (∫ x : Coordinates 4, (edgeWeight v f L (x 0) (x 1)*edgeWeight v f L (x 2) (x 3))*sineDensity x) = ∫ z : P4, H z := by
    rw [←chart_preserving.integral_comp chart.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards with z
    change (edgeWeight v f L (chart z 0) (chart z 1)*edgeWeight v f L (chart z 2) (chart z 3))*_ = _
    have eqEdge (p : Plane) : edgeWeight v f L p.1 (p.1+p.2)=g p := by simp [edgeWeight,g,edgeGap]
    have h0 : chart z 0 = z.1.1 := rfl
    have h1 : chart z 1 = z.1.1+z.1.2 := rfl
    have h2 : chart z 2 = z.2.1 := rfl
    have h3 : chart z 3 = z.2.1+z.2.2 := rfl
    rw [h0,h1,h2,h3,eqEdge,eqEdge]
  have hP : (∫ z : P4, P z) = (∫ z : Plane, y z)^2 := by rw [pow_two]; exact integral_prod_mul y y
  rw [h4,integral_pair_edge,div_pow,←sub_div]
  change |((∫ z : P4, H z)-(∫ z : Plane, y z)^2)/L^2| ≤ _
  rw [←hP,← integral_sub iH iP]
  change |(∫ z : P4, T z)/L^2| ≤ _
  have hFub : (∫ z : P4, T z) = ∫ a : ℝ, ∫ u : ℝ, ∫ w : ℝ, ∫ b : ℝ, T ((a,u),(b,w)) := by
    rw [show (∫ z : P4, T z)=∫ z : Plane, ∫ r : Plane,T (z,r) from integral_prod T iT,
      show (∫ z : Plane, ∫ r : Plane,T (z,r)) = ∫ a : ℝ, ∫ u : ℝ, ∫ r : Plane,T ((a,u),r) from integral_prod _ iT.integral_prod_left]
    have hinner : ∀ᵐ z : Plane, (∫ r : Plane,T (z,r)) = ∫ w : ℝ, ∫ b : ℝ,T (z,(b,w)) :=
      iT.prod_right_ae.mono fun z iz => integral_prod_symm _ iz
    apply integral_congr_ae
    filter_upwards [Measure.ae_ae_of_ae_prod hinner] with a ha
    exact integral_congr_ae ha
  rw [hFub]
  convert! four_distinct_variance_bound v f iv if' hb hL using 1
  congr 2
  apply integral_congr_ae
  filter_upwards with a
  apply integral_congr_ae
  filter_upwards with u
  apply integral_congr_ae
  filter_upwards with w
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with b
  simp only [T,H,P,g,y,edgeGap,refPairGap,pairRho,pairCovarianceDensity,chart_vec]
  ring

#print axioms four_distinct_raw_variance
end Work2.W8
