module

public import Work2.W8WindowCutoffTransfer

@[expose] public section

/-! The mean and seven square terms give a common eight-test tolerance for the sixth certificate inequality. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Work2.W8
open Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Config}

def factorialTestDiscrepancy {n : ℕ} (P : Measure Ω) (X : Ω → Config) (F : SchwartzMap (Coordinates n) ℂ) :=
  ‖(∫ ω, (X ω).factorialSum F ∂P) - ∫ x, F x*(sineDensity x : ℂ)‖

theorem taperedDiscrepancy_eq_test {n : ℕ} (hX : Measurable X) {g : Coordinates n → ℝ} {a : ℝ}
    (hI : Integrable g (absoluteLaw P X n))
    (F : SchwartzMap (Coordinates n) ℂ) (hF : ∀ x, F x = (g x*coordinateTaper a x : ℝ)) :
    taperedDiscrepancy (absoluteLaw P X n) g a = factorialTestDiscrepancy P X F := by
  have hi : Integrable (fun x => g x*coordinateTaper a x) (absoluteLaw P X n) := by
    refine hI.norm.mono' (hI.1.mul (coordinateTaper_measurable a).aestronglyMeasurable) (ae_of_all _ (fun x => ?_))
    rw [norm_mul,Real.norm_of_nonneg (coordinateTaper_unit a x).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (coordinateTaper_unit a x).2
  have hEq : (⇑F : Coordinates n → ℂ) = fun x => ((g x*coordinateTaper a x : ℝ) : ℂ) := funext hF
  unfold factorialTestDiscrepancy taperedDiscrepancy
  rw [←absoluteLaw_integral hX (hEq ▸ hi.ofReal)]
  simp_rw [hF,←Complex.ofReal_mul,integral_complex_ofReal,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

def pairCutoffBudget (t L : ℝ) (f : ℝ → ℝ) := L*t/(16*(|refMean QuantWindows.v f L|+1))
def diagramCutoffBudget (t L : ℝ) := L^2*t/56

def EightDiscrepancies (P : Measure Ω) (X : Ω → Config) (t L : ℝ) (f : ℝ → ℝ) (a : ℝ) : Prop :=
  taperedDiscrepancy (absoluteLaw P X 2) (pairKernel f L) a ≤ pairCutoffBudget t L f/3 ∧
  ∀ d : PairDiagram, taperedDiscrepancy (absoluteLaw P X d.arity) (weightedDiagram d QuantWindows.v f L) a
    ≤ diagramCutoffBudget t L/3

theorem eventually_eight_discrepancies {t L : ℝ} (ht : 0<t) (hL : 0<L) {f : ℝ → ℝ}
    (hf : Measurable f) (hfb : ∀ x, |f x| ≤ 1) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Config),
      Measurable X → UnitCellL4 P X → EightDiscrepancies P X t L f a → PairDiscrepancies P X t L f := by
  have H {n : ℕ} (i j : Fin n) : Measurable (fun x : Coordinates n => weightedEdge QuantWindows.v f L (x i) (x j)) :=
    ((QuantWindows.v_continuous.measurable.comp ((measurable_pi_apply i).div_const _)).mul
      (QuantWindows.v_continuous.measurable.comp ((measurable_pi_apply j).div_const _))).mul
      (hf.comp ((measurable_pi_apply j).sub (measurable_pi_apply i)))
  have Bp (x : Coordinates 2) : |pairKernel f L x| ≤ 1*∏ i,QuantWindows.v (x i/L) := by
    simpa only [one_mul,Fin.prod_univ_two] using! weightedEdge_bound (L:=L) (a:=x 0) (b:=x 1) hfb
  have Ep : 0 < pairCutoffBudget t L f := by unfold pairCutoffBudget;positivity
  have Ed : 0 < diagramCutoffBudget t L := by unfold diagramCutoffBudget;positivity
  have hp := eventually_taper_transfer (Ω:=Ω) (by decide) (by decide) (g:=pairKernel f L) (H _ _) hL
    (by norm_num : 0≤(1:ℝ)) Ep Bp
  have hd (d : PairDiagram) := eventually_taper_transfer (Ω:=Ω) (n:=d.arity) (by cases d <;> decide) (by cases d <;> decide)
    (g:=weightedDiagram d QuantWindows.v f L) ((H _ _).mul (H _ _)) hL
    (by norm_num : 0≤(1:ℝ)) Ed (fun x => by simpa only [one_mul] using! weightedDiagram_bound d L hfb x)
  filter_upwards [hp,eventually_all.mpr hd] with a ha hb
  intro P _ X hX hc hT
  constructor
  · have h := ha P X hX hc hT.1
    unfold refMean at *
    change |_/L-_/L| ≤ _
    rw [←sub_div,abs_div,abs_of_pos hL]
    apply (div_le_iff₀ hL).mpr
    exact h.trans_eq (by unfold pairCutoffBudget refMean;ring)
  · intro d
    have h := hb d P X hX hc (hT.2 d)
    rw [←sub_div,abs_div,abs_of_pos (sq_pos_of_pos hL)]
    apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
    exact h.trans_eq (by unfold diagramCutoffBudget;ring)

theorem eventually_weighted_variance {t : ℝ} (ht : 0<t) (hu : t≤1/16) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Config),
      Measurable X → UnitCellL4 P X →
      EightDiscrepancies P X t (Quantitative.Lscale t) (Cutoffs.innerPolynomial t ht) a →
      (∫ ω, (Quantitative.weightedPair (X ω) (Quantitative.Lscale t) (Cutoffs.innerPolynomial t ht)
        - refMean QuantWindows.v (Cutoffs.innerPolynomial t ht) (Quantitative.Lscale t))^2 ∂P) ≤ 8*t+t/4 := by
  have hL : 0<Quantitative.Lscale t := by unfold Quantitative.Lscale;positivity
  filter_upwards [eventually_eight_discrepancies (Ω:=Ω) ht hL (Cutoffs.innerPolynomial_continuous ht).measurable
    (inner_mark_le_one ht (by linarith))] with a ha
  exact fun P _ X hX hc he => weighted_phys_variance ht hu rfl hX hc (ha P X hX hc he)

#print axioms taperedDiscrepancy_eq_test
#print axioms eventually_eight_discrepancies
#print axioms eventually_weighted_variance
end Work2.W8
