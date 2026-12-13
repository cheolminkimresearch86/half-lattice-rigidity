module

public import Work2.W8QuantVariance
public import Work2.W8QuantWindows
public import Work2.W8InnerNorms

@[expose] public section

/-! Reference variance at the specified polynomial cutoff and manuscript scale. -/
noncomputable section
open MeasureTheory
namespace Work2.W8

theorem printed_variance_eight {t L : ℝ} (ht : 0<t) (ht' : t≤1/16)
    (hL : L=10^4*t^(-(9/8:ℝ))) :
    refQuadraticVariance QuantWindows.v (Cutoffs.innerPolynomial t ht) L ≤ 8*t := by
  have hh : t<1/8 := by linarith
  exact reference_variance_eight _ _ QuantWindows.v_continuous.measurable
    (Cutoffs.innerPolynomial_continuous ht).measurable QuantWindows.v_integrable
    (Cutoffs.innerPolynomial_integrable ht hh) (Cutoffs.innerPolynomial_squared ht hh).1
    (Cutoffs.innerPolynomial_even ht) ht (by linarith) hL
    (fun x => (abs_of_nonneg (QuantWindows.v_nonneg x)).le.trans (QuantWindows.v_le_one x))
    QuantWindows.integral_abs_v_le (Cutoffs.innerPolynomial_L1 ht hh) (Cutoffs.innerPolynomial_L2_sq ht hh)

#print axioms printed_variance_eight
end Work2.W8
