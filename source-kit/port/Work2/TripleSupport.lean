module

public import Work2.TripleBand
public import Work2.SpectralSmooth

@[expose] public section

/-! Strict three-variable Fourier support of the contracted triangle with any
L¹ cutoff of sufficiently small frequency width. -/

open MeasureTheory Set Filter
open scoped Interval BigOperators

namespace Work2

private noncomputable def boxMeasure : Measure ℝ := volume.restrict (Ioc (-(1/2)) (1/2))

private instance : IsFiniteMeasure boxMeasure := by
  constructor
  simp [boxMeasure, Real.volume_Ioc]

private abbrev Box := ℝ × ℝ × ℝ
private noncomputable def cubeMeasure := boxMeasure.prod (boxMeasure.prod boxMeasure)

private instance : IsFiniteMeasure cubeMeasure := by unfold cubeMeasure; infer_instance

private noncomputable def triangleFreq (r : ℝ) (p : Box) : Model.Coordinates 3 :=
  ![-r*(p.1+p.2.1), r*(p.1+p.2.2), r*(p.2.1-p.2.2)]

private theorem freq_continuous (r : ℝ) : Continuous (triangleFreq r) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [triangleFreq] <;> fun_prop

private theorem ae_box : ∀ᵐ a ∂boxMeasure, |a| ≤ 1/2 := by
  filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) (measurableSet_Ioc :
    MeasurableSet (Ioc (-(1/2):ℝ) (1/2)))] with a ha
  exact abs_le.mpr ⟨ha.1.le,ha.2⟩

private theorem ae_cube : ∀ᵐ p ∂cubeMeasure, |p.1| ≤ 1/2 ∧ |p.2.1| ≤ 1/2 ∧ |p.2.2| ≤ 1/2 := by
  unfold cubeMeasure
  refine (Measure.ae_prod_iff_ae_ae (p := fun p : Box =>
    |p.1| ≤ 1/2 ∧ |p.2.1| ≤ 1/2 ∧ |p.2.2| ≤ 1/2) ?_).mpr ?_
  · exact (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const).inter
      ((measurableSet_le (continuous_abs.measurable.comp (measurable_fst.comp measurable_snd)) measurable_const).inter
        (measurableSet_le (continuous_abs.measurable.comp (measurable_snd.comp measurable_snd)) measurable_const))
  filter_upwards [ae_box] with a ha
  apply (Measure.ae_prod_iff_ae_ae (p:=fun p : ℝ × ℝ =>
    |a| ≤ 1/2 ∧ |p.1| ≤ 1/2 ∧ |p.2| ≤ 1/2) (by
    simp only [ha, true_and]
    exact (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const).inter (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const))).mpr
  filter_upwards [ae_box] with b hb
  filter_upwards [ae_box] with c hc
  exact ⟨ha,hb,hc⟩

noncomputable def absoluteTriple (r : ℝ) (x : Model.Coordinates 3) : ℂ :=
  (realTriple r (x 1 - x 0,x 2 - x 0) : ℝ)

private theorem absoluteTriple_box (r : ℝ) (x : Model.Coordinates 3) :
    absoluteTriple r x = ∫ p : Box, coordinateWave (triangleFreq r p) x ∂cubeMeasure := by
  let G := fun p : Box => coordinateWave (triangleFreq r p) x
  have hG : Continuous G := by
    dsimp only [G, coordinateWave]
    simp [triangleFreq, Fin.sum_univ_succ]
    fun_prop
  have hi : Integrable G cubeMeasure := (integrable_const (μ := cubeMeasure) (1:ℝ)).mono'
    hG.aestronglyMeasurable (ae_of_all _ fun p => (norm_coordinateWave _ _).le)
  have hi' (a : ℝ) : Integrable (fun q : ℝ × ℝ => G (a,q)) (boxMeasure.prod boxMeasure) :=
    (integrable_const (μ := boxMeasure.prod boxMeasure) (1:ℝ)).mono'
      ((hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun p => (norm_coordinateWave _ _).le)
  change (realTriple r _ : ℂ) = ∫ p, G p ∂boxMeasure.prod (boxMeasure.prod boxMeasure)
  rw [realTriple_eq_bandIntegral, integral_prod G hi]
  simp_rw [integral_prod _ (hi' _), intervalIntegral.integral_of_le
    (by norm_num : (-(1/2):ℝ) ≤ 1/2)]
  refine integral_congr_ae (ae_of_all _ fun a => integral_congr_ae (ae_of_all _ fun b =>
    integral_congr_ae (ae_of_all _ fun c => ?_)))
  dsimp [wave,G,coordinateWave,triangleFreq]
  congr 3
  simp [Fin.sum_univ_succ]
  ring

theorem tsupport_absoluteTriple_cutoff {r δ : ℝ} (hr : 0 ≤ r)
    {χ : Model.Coordinates 3 → ℂ} (hχ : Measurable χ) (hiχ : Integrable χ)
    (hδ : ∀ η ∈ tsupport (Model.fourier χ), ∑ i, |η i| ≤ δ) :
    tsupport (Model.fourier (fun x => absoluteTriple r x * χ x)) ⊆
      {ξ | ∑ i, |ξ i| ≤ 2*r+δ} := by
  simp_rw [absoluteTriple_box r]
  have h := tsupport_spectral_cutoff_subset cubeMeasure (freq_continuous r).measurable
    (a := fun _ => (1:ℂ)) measurable_const (integrable_const _) hχ hiχ
    (K := {ξ : Model.Coordinates 3 | ∑ i, |ξ i| ≤ 2*r+δ}) (isClosed_le (by fun_prop) continuous_const)
  simp only [one_mul] at h
  apply h
  filter_upwards [ae_cube] with p hp
  intro η hη
  have h₁ : ∑ i, |triangleFreq r p i| ≤ 2*r := by
    have ht := triple_box_frequency_bound hr hp.1 hp.2.1 hp.2.2
    rw [show r*(p.1+p.2.2) + r*(p.2.1-p.2.2) = r*(p.1+p.2.1) by ring] at ht
    simp [triangleFreq, Fin.sum_univ_succ, abs_mul, abs_of_nonneg hr] at ht ⊢
    linarith
  change ∑ i, |triangleFreq r p i + η i| ≤ _
  calc
    _ ≤ ∑ i, (|triangleFreq r p i| + |η i|) := Finset.sum_le_sum fun i _ => abs_add_le _ _
    _ ≤ 2*r+δ := by rw [Finset.sum_add_distrib]; exact add_le_add h₁ (hδ η hη)

theorem temperate_absoluteTriple (r : ℝ) : Function.HasTemperateGrowth (absoluteTriple r) := by
  let ν := Measure.map (triangleFreq r) cubeMeasure
  have hrep : absoluteTriple r = (fun x => ∫ u, coordinateWave u x ∂ν) := by
    funext x
    rw [absoluteTriple_box, integral_map (freq_continuous r).aemeasurable]
    apply Continuous.aestronglyMeasurable
    unfold coordinateWave
    fun_prop
  rw [hrep]
  apply temperate_characteristic ν (R:=|r|)
  apply (ae_map_iff (freq_continuous r).aemeasurable (measurableSet_le continuous_norm.measurable
    measurable_const)).mpr
  filter_upwards [ae_cube] with p hp
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg r)).mpr
  intro i
  obtain ⟨ha,hb,hc⟩ := hp
  have A := (abs_add_le p.1 p.2.1).trans (show |p.1|+|p.2.1| ≤ 1 by linarith)
  have B := (abs_add_le p.1 p.2.2).trans (show |p.1|+|p.2.2| ≤ 1 by linarith)
  have C := (abs_sub p.2.1 p.2.2).trans (show |p.2.1|+|p.2.2| ≤ 1 by linarith)
  fin_cases i <;> simp [triangleFreq, abs_mul, Real.norm_eq_abs] <;>
    apply mul_le_of_le_one_right (abs_nonneg r) <;> assumption

/-- Schwartz regularization of the actual contracted three-point kernel. -/
noncomputable def regularizedTriple (r : ℝ) (χ : SchwartzMap (Model.Coordinates 3) ℂ) :
    SchwartzMap (Model.Coordinates 3) ℂ :=
  (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (temperate_absoluteTriple r)) χ

theorem regularizedTriple_apply (r : ℝ) (χ : SchwartzMap (Model.Coordinates 3) ℂ) (x) :
    regularizedTriple r χ x = absoluteTriple r x * χ x := mul_comm _ _

theorem strict_regularizedTriple {r δ : ℝ} (hr : 0 ≤ r) (hmargin : 2*r+δ < 2)
    (χ : SchwartzMap (Model.Coordinates 3) ℂ)
    (hδ : ∀ η ∈ tsupport (Model.fourier χ), ∑ i, |η i| ≤ δ) :
    Model.StrictTest (regularizedTriple r χ) := by
  have hfun : (⇑(regularizedTriple r χ)) = fun x => absoluteTriple r x * χ x :=
    funext (regularizedTriple_apply r χ)
  have ht := tsupport_absoluteTriple_cutoff hr χ.continuous.measurable χ.integrable hδ
  unfold Model.StrictTest
  rw [hfun]
  constructor
  · apply (isCompact_closedBall (0 : Model.Coordinates 3) 2).of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonempty ξ).mpr
    intro i
    exact (Finset.single_le_sum (f := fun i => |ξ i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans
      ((ht hξ).trans hmargin.le)
  · exact fun ξ hξ => (ht hξ).trans_lt hmargin

#print axioms Work2.temperate_absoluteTriple
#print axioms Work2.regularizedTriple_apply
#print axioms Work2.strict_regularizedTriple
#print axioms Work2.tsupport_absoluteTriple_cutoff

end Work2
