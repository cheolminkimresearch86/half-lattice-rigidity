module

public import Work2.W8QuantOverlap
public import Work2.W8QuantVarScale
public import Work2.W8RobustQuartic

@[expose] public section

/-! Sine-reference variance of the quantitative pair test: all seven diagrams. -/
noncomputable section
open MeasureTheory
namespace Work2.W8
open Model

def refMean (v f : ℝ → ℝ) (L : ℝ) := (∫ x : Coordinates 2, weightedEdge v f L (x 0) (x 1)*sineDensity x)/L

def refQuadraticVariance (v f : ℝ → ℝ) (L : ℝ) :=
  (∑ d : PairDiagram, diagramIntegral d v f L)/L^2 - (refMean v f L)^2

theorem quantitative_reference_variance (v f : ℝ → ℝ) (mv : Measurable v) (mf : Measurable f)
    (iv : Integrable v) (if' : Integrable f) (if₂ : Integrable (fun t => f t ^ 2))
    (hef : ∀ t, f (-t)=f t) {L : ℝ} (hv : ∀ t, |v t|≤1) (hL : 0<L)
    (hv₁ : (∫ t, |v t|) ≤ 16) :
    refQuadraticVariance v f L ≤ 16/L*(24*(∫ t, |f t|)^2+2*(∫ t, f t ^ 2)) := by
  let D := fun d => diagramIntegral d v f L
  let V := ∫ a, |v a|
  let F := ∫ t, |f t|
  let U := ∫ t, f t ^ 2
  have hD := four_distinct_raw_variance v f mv mf iv if' hv hL
  change |D .disjoint / L^2 - (refMean v f L)^2| ≤ 16*(1:ℝ)^3/L*V*F^2 at hD
  have hQ := (le_abs_self _).trans hD
  have hT (d : PairDiagram) (hd : d.arity = 3) : D d/L^2 ≤ V*F^2/L := by
    have h := (le_abs_self _).trans (three_label_weighted iv if' hv hL d hd)
    apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
    convert! h using 1 <;> field_simp <;> ring
  have hP (d : PairDiagram) (hd : d.arity = 2) : D d/L^2 ≤ V*U/L := by
    have h := (le_abs_self _).trans (two_label_weighted iv if₂ hef hv hL d hd)
    apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
    convert! h using 1 <;> field_simp <;> ring
  have hall : (Finset.univ : Finset PairDiagram) = {.disjoint,.sameStarts,.startEnd,.endStart,.sameEnds,.parallel,.reversed} := by decide
  have hz : 0≤U := integral_nonneg (fun _ => sq_nonneg _)
  have ve : 0≤V := integral_nonneg (fun _ => abs_nonneg _)
  change (∑ d, D d)/L^2 - (refMean v f L)^2 ≤ _
  calc
    _ ≤ V/L*(20*F^2+2*U) := by
      rw [hall]
      simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,reduceCtorEq,or_self,
        not_false_eq_true,Finset.sum_singleton,add_div,one_pow] at *
      linear_combination hQ + hT .sameStarts rfl + hT .startEnd rfl + hT .endStart rfl + hT .sameEnds rfl + hP .parallel rfl + hP .reversed rfl
    _ ≤ 16/L*(24*F^2+2*U) := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right hv₁ hL.le
      · nlinarith [sq_nonneg F]
      · positivity
      · positivity

theorem reference_variance_eight (v f : ℝ → ℝ) (mv : Measurable v) (mf : Measurable f)
    (iv : Integrable v) (if' : Integrable f) (if₂ : Integrable (fun t => f t ^ 2))
    (hef : ∀ t, f (-t)=f t) {t L : ℝ} (ht : 0<t) (ht₁ : t≤1) (hL : L=10^4*t^(-(9/8:ℝ)))
    (hv : ∀ x, |v x|≤1) (hv₁ : (∫ x, |v x|)≤16) (hf₁ : (∫ x, |f x|)≤3+2*Real.log (1/t))
    (hf₂ : (∫ x, f x ^ 2) ≤ 1) :
    refQuadraticVariance v f L ≤ 8*t := by
  have hp : 0<L := by rw [hL]; positivity
  apply (quantitative_reference_variance v f mv mf iv if' if₂ hef hv hp hv₁).trans
  calc
    _ ≤ 16/L*(24*(3+2*Real.log (1/t))^2+2) := by
      have h := pow_le_pow_left₀ (integral_nonneg (fun x => abs_nonneg (f x))) hf₁ 2
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ ≤ 7.6832*t := variance_scale ht ht₁ hL
    _ ≤ _ := by linarith
#print axioms quantitative_reference_variance
#print axioms reference_variance_eight
end Work2.W8
