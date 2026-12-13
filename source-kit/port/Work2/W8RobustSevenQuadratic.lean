module

public import Work2.W8RobustQuadratic
public import Work2.W8WindowReference
public import Work2.W8NyquistScales

@[expose] public section

/-! Conditional expectation of the true edge statistic from the seven
physical correlation bounds, including the ordinary diagonal positivity. -/
noncomputable section
open MeasureTheory Set
namespace Work2.W8
open Model Quantitative QuantWindows Cutoffs

theorem seven_quadratic_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω→Config} (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {t : ℝ} (ht : 0<t) (ht' : t≤1/16) (hseven : SevenBounds P X t ht) {E : Set Ω} (me : MeasurableSet E) :
    (∫ ω in E, weightedPair (X ω) (Lscale t) (edgeMark t ht) ∂P) ≤ 5/16*P.real E+42*t := by
  let L := Lscale t
  let fi := innerPolynomial t ht
  let fe := edgeMark t ht
  let m := refMean v fi L
  have hLl : 10^4/t≤L := Lscale_lower ht (by linarith)
  have hL : 1≤L := (by rw [le_div_iff₀ ht];linarith : 1≤10^4/t).trans hLl
  have hLp : 0<L := by linarith
  have hLT : (1/L)≤t := by
    rw [div_le_iff₀ hLp] 
    have hh := (div_le_iff₀ ht).mp hLl
    linarith [mul_comm L t]
  obtain ⟨_,hcell,_,_,_,hvar,hord⟩ := hseven
  have hu : t<1/8 := by linarith
  have hem := weightedPair_moments (edgeMark_continuous ht).measurable (edge_mark_le_one ht hu) hX hcell hLp m
  have him := weightedPair_moments (innerPolynomial_continuous ht).measurable (inner_mark_le_one ht hu) hX hcell hLp m
  apply quadratic_event_bound me ht.le (m:=m) _ (fun ω=>weightedPair (X ω) L fi) (fun ω=>weightedPair (X ω) L fe)
    (fun ω=>ordinaryPair (X ω) L (fun u=>fe u-fi u)) hem.1 him.2
    (ordinaryPair_sub_integrable ht ht' hLp hX hs (hm.lower hX (by decide)) hcell)
    (edge_ordinary_nonnegative hX hs hm hL ht) (edge_pair_dominated hX hcell hLp ht hu) hvar hord
  have hmean : m ≤ 1/4+4*t+1/(4*L) := (inner_reference_mean ht ht' hL).2
  rw [show 1/(4*L)=(1/L)/4 by ring] at hmean
  linarith

#print axioms seven_quadratic_event
end Work2.W8
