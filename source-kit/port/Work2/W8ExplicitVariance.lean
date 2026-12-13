module

public import Work2.W8FiniteVariance
public import Work2.W8EffectiveTransfer
public import Work2.W8WindowReference
public import Work2.W8NyquistScales

@[expose] public section

/-! Explicit common taper width for the mean and seven factorial square terms. -/
noncomputable section
open MeasureTheory Set
namespace Work2.W8
open Model Quantitative

def varianceEnvelope (L : ℝ) : ℝ :=
  max 1 (max (taperConstant 2 (5^2) 1 L) (max (taperConstant 3 (5^3) 1 L) (taperConstant 4 (5^4) 1 L)))

def varianceTaper (t L : ℝ) : ℝ := min (t/2) ((min (L*t/32) (L^2*t/56)/3)/varianceEnvelope L)

theorem varianceTaper_pos {t L : ℝ} (ht : 0<t) (hL : 0<L) : 0<varianceTaper t L := by
  have hZ : 0<varianceEnvelope L := zero_lt_one.trans_le (le_max_left _ _)
  exact lt_min (by positivity) (div_pos (div_pos (lt_min (by positivity) (by positivity)) (by norm_num)) hZ)

theorem varianceTaper_band (t L : ℝ) : varianceTaper t L≤t/2 := min_le_left _ _

theorem eight_discrepancies_from_errors {Ω : Type*} [MeasurableSpace Ω]
    {t L a : ℝ} (ht : 0<t) (hL : 0<L) {f : ℝ → ℝ}
    (hf : Measurable f) (hfb : ∀ x, |f x| ≤ 1)
    (hcore : |a| * taperConstant 2 (5^2) 1 L ≤ pairCutoffBudget t L f/3)
    (hdias : ∀ d : PairDiagram, |a| * taperConstant d.arity (5^d.arity) 1 L ≤ diagramCutoffBudget t L/3) :
    ∀ (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Config),
      Measurable X → UnitCellL4 P X → EightDiscrepancies P X t L f a → PairDiscrepancies P X t L f := by
  have H {n : ℕ} (i j : Fin n) : Measurable (fun x : Coordinates n => weightedEdge QuantWindows.v f L (x i) (x j)) :=
    ((QuantWindows.v_continuous.measurable.comp ((measurable_pi_apply i).div_const _)).mul
      (QuantWindows.v_continuous.measurable.comp ((measurable_pi_apply j).div_const _))).mul
      (hf.comp ((measurable_pi_apply j).sub (measurable_pi_apply i)))
  have Bp (x : Coordinates 2) : |pairKernel f L x| ≤ 1*∏ i,QuantWindows.v (x i/L) := by
    simpa only [one_mul,Fin.prod_univ_two] using! weightedEdge_bound (L:=L) (a:=x 0) (b:=x 1) hfb
  have Ep : 0 < pairCutoffBudget t L f := by unfold pairCutoffBudget;positivity
  have Ed : 0 < diagramCutoffBudget t L := by unfold diagramCutoffBudget;positivity
  have hp := effective_taper_transfer (Ω:=Ω) (by decide) (by decide) (g:=pairKernel f L) (H _ _) hL
    (by norm_num : 0≤(1:ℝ)) Ep Bp
  have hd (d : PairDiagram) := effective_taper_transfer (Ω:=Ω) (n:=d.arity) (by cases d <;> decide) (by cases d <;> decide)
    (g:=weightedDiagram d QuantWindows.v f L) ((H _ _).mul (H _ _)) hL
    (by norm_num : 0≤(1:ℝ)) Ed (fun x => by simpa only [one_mul] using! weightedDiagram_bound d L hfb x)
  intro P _ X hX hc hT
  constructor
  · have h := hp a hcore P X hX hc hT.1
    unfold refMean at *
    change |_/L-_/L| ≤ _
    rw [←sub_div,abs_div,abs_of_pos hL]
    apply (div_le_iff₀ hL).mpr
    exact h.trans_eq (by unfold pairCutoffBudget refMean;ring)
  · intro d
    have h := hd d a (hdias d) P X hX hc (hT.2 d)
    rw [←sub_div,abs_div,abs_of_pos (sq_pos_of_pos hL)]
    apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
    exact h.trans_eq (by unfold diagramCutoffBudget;ring)

theorem eight_discrepancies_at_width {Ω : Type*} [MeasurableSpace Ω]
    {t L : ℝ} (ht : 0<t) (hL : 0<L) {f : ℝ → ℝ}
    (hf : Measurable f) (hfb : ∀ x, |f x| ≤ 1) (hm : |refMean QuantWindows.v f L|≤1) :
    ∀ (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Config),
      Measurable X → UnitCellL4 P X → EightDiscrepancies P X t L f (varianceTaper t L) → PairDiscrepancies P X t L f := by
  let a := varianceTaper t L
  have hZ : 0<varianceEnvelope L := zero_lt_one.trans_le (le_max_left _ _)
  have hsmall : |a| *varianceEnvelope L ≤ min (L*t/32) (L^2*t/56)/3 := by
    rw [abs_of_pos (varianceTaper_pos ht hL)]
    exact (le_div_iff₀ hZ).mp (min_le_right _ _)
  have hd2 : taperConstant 2 (5^2) 1 L≤varianceEnvelope L := (le_max_left ..).trans (le_max_right ..)
  have hd3 : taperConstant 3 (5^3) 1 L≤varianceEnvelope L := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hd4 : taperConstant 4 (5^4) 1 L≤varianceEnvelope L := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hcore : |a| * taperConstant 2 (5^2) 1 L ≤ pairCutoffBudget t L f/3 := by
    apply ((mul_le_mul_of_nonneg_left hd2 (abs_nonneg a)).trans hsmall).trans
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply (min_le_left ..).trans
    unfold pairCutoffBudget
    apply div_le_div_of_nonneg_left (mul_nonneg hL.le ht.le) (by positivity)
    linarith
  have hdias (d : PairDiagram) : |a| * taperConstant d.arity (5^d.arity) 1 L ≤ diagramCutoffBudget t L/3 := by
    have h : taperConstant d.arity (5^d.arity) 1 L≤varianceEnvelope L := by cases d <;> first | exact hd2 | exact hd3 | exact hd4
    exact ((mul_le_mul_of_nonneg_left h (abs_nonneg a)).trans hsmall).trans (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num))
  exact eight_discrepancies_from_errors ht hL hf hfb hcore hdias

theorem variance_width_certificate {Ω : Type*} [MeasurableSpace Ω] {t : ℝ} (ht : 0<t) (hu : t≤1/16) :
    ∀ (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Config),
      Measurable X → UnitCellL4 P X →
      EightDiscrepancies P X t (Lscale t) (Cutoffs.innerPolynomial t ht) (varianceTaper t (Lscale t)) →
      (∫ ω, (weightedPair (X ω) (Lscale t) (Cutoffs.innerPolynomial t ht)
        - refMean QuantWindows.v (Cutoffs.innerPolynomial t ht) (Lscale t))^2 ∂P) ≤ 8*t+t/4 := by
  intro P _ X hX hc he
  have hL : 0<Lscale t := by unfold Lscale;positivity
  have h1 : 1≤Lscale t := ((one_le_div₀ ht).2 (by linarith : t≤10^4)).trans (Lscale_lower ht (by linarith))
  have hmean := QuantWindows.inner_reference_mean ht hu h1
  have hsmall : 1/(4*Lscale t)≤1/4 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hm : |refMean QuantWindows.v (Cutoffs.innerPolynomial t ht) (Lscale t)|≤1 := by rw [abs_of_nonneg hmean.1];linarith [hmean.2]
  exact weighted_phys_variance ht hu rfl hX hc (eight_discrepancies_at_width ht hL (Cutoffs.innerPolynomial_continuous ht).measurable
    (inner_mark_le_one ht (by linarith)) hm P X hX hc he)

#print axioms variance_width_certificate
end Work2.W8
