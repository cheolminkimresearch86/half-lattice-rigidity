module

public import Work2.W8PolynomialL1
public import Work2.W8QuantVarianceFinal
public import Work2.QuantitativeTarget

@[expose] public section

/-! The physical transfer giving the sixth inequality of the seven bounds. -/
noncomputable section
open MeasureTheory Filter Set
namespace Work2.W8
open Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Config}

theorem inner_mark_le_one {t : ℝ} (ht : 0<t) (hu : t<1/8) (x : ℝ) :
    |Cutoffs.innerPolynomial t ht x|≤1 := by
  apply (Cutoffs.innerPolynomial_envelope ht hu x).trans
  unfold Cutoffs.envelope
  split
  · rfl
  · exact (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans (min_le_left _ _)

theorem weighted_L1 {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, |f x|≤1)
    (hX : Measurable X) (hC : UnitCellL4 P X) {L : ℝ} (hL : 0<L) :
    Integrable (fun x : Coordinates 2 => weightedEdge QuantWindows.v f L (x 0) (x 1)) (absoluteLaw P X 2) ∧
    ∀ d : PairDiagram, Integrable (weightedDiagram d QuantWindows.v f L) (absoluteLaw P X d.arity) := by
  have mv := QuantWindows.v_continuous.measurable
  have hg {n : ℕ} (a b : Fin n) : Measurable (fun x : Coordinates n =>
    weightedEdge QuantWindows.v f L (x a) (x b)) :=
    ((mv.comp ((measurable_pi_apply a).div_const _)).mul (mv.comp ((measurable_pi_apply b).div_const _))).mul
      (hf.comp ((measurable_pi_apply b).sub (measurable_pi_apply a)))
  constructor
  · apply integrable_product_windows (by decide) (by decide) hX hC (hg _ _) hL
    intro x
    simpa only [Fin.prod_univ_two] using! weightedEdge_bound (L:=L) (a:=x 0) (b:=x 1) hb
  · intro d
    apply integrable_product_windows (by cases d <;> decide) (by cases d <;> decide) hX hC
      ((hg _ _).mul (hg _ _)) hL (weightedDiagram_bound d L hb)

def pairKernel (f : ℝ → ℝ) (L : ℝ) (x : Coordinates 2) := weightedEdge QuantWindows.v f L (x 0) (x 1)

def PairDiscrepancies (P : Measure Ω) (X : Ω → Config) (t L : ℝ) (f : ℝ → ℝ) : Prop :=
  |(∫ x, pairKernel f L x ∂absoluteLaw P X 2)/L - refMean QuantWindows.v f L| ≤
    t / (16*(|refMean QuantWindows.v f L|+1)) ∧
  ∀ d : PairDiagram, |(∫ x, weightedDiagram d QuantWindows.v f L x ∂absoluteLaw P X d.arity)/L^2
    - diagramIntegral d QuantWindows.v f L / L^2| ≤ t/56

theorem weighted_phys_variance {t L : ℝ} (ht : 0<t) (ht' : t≤1/16) (hL : L=Quantitative.Lscale t)
    (hX : Measurable X) (hc : UnitCellL4 P X)
    (herr : PairDiscrepancies P X t L (Cutoffs.innerPolynomial t ht)) :
    (∫ ω, (Quantitative.weightedPair (X ω) L (Cutoffs.innerPolynomial t ht)
      - refMean QuantWindows.v (Cutoffs.innerPolynomial t ht) L)^2 ∂P) ≤ 8*t+t/4 := by
  let f := Cutoffs.innerPolynomial t ht
  let V := QuantWindows.v
  let m := refMean V f L
  have hLp : 0<L := by rw [hL,Quantitative.Lscale];positivity
  obtain ⟨hi, hd⟩ := weighted_L1 (Cutoffs.innerPolynomial_continuous ht).measurable
    (inner_mark_le_one ht (by linarith)) hX hc hLp
  have he := weighted_mean_square hX V f L m hi hd
  have h8 := printed_variance_eight ht ht' hL
  let A (d : PairDiagram) := ∫ x, weightedDiagram d V f L x ∂absoluteLaw P X d.arity
  let S (d : PairDiagram) := diagramIntegral d V f L
  let M := (∫ x, pairKernel f L x ∂absoluteLaw P X 2)/L
  have hsum : (∑ d, A d)/L^2 ≤ (∑ d, S d)/L^2 + t/8 := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun d _ =>
      (le_abs_self _).trans (herr.2 d))
    change ∑ d, (A d/L^2-S d/L^2) ≤ ∑ _d : PairDiagram, t/56 at hh
    simp only [Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    rw [show Fintype.card PairDiagram=7 by decide] at hh
    linarith
  have hM : -2*m*(M-m) ≤ t/8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 16*(|m|+1))).mp herr.1
    change |M-m| * (16*(|m|+1)) ≤ t at h
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [abs_nonneg (M-m)]
  change (∫ ω, (sampleWeightedPair (X ω) V f L - m)^2 ∂P) ≤ _
  change (∫ ω, (sampleWeightedPair (X ω) V f L - m)^2 ∂P) = (∑ d, A d)/L^2-2*m*M+m^2 at he
  change (∑ d, S d)/L^2-m^2 ≤ 8*t at h8
  linarith

#print axioms weighted_L1
#print axioms weighted_phys_variance
end Work2.W8
