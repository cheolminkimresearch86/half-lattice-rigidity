module

public import EP1UpperPublic

@[expose] public section
#check EP1Upper.transform_spec
#print axioms EP1Upper.transform_spec
#check EP1Upper.Admissible
#print EP1Upper.Admissible
#print EP1Upper.cost

/-- Exact equality of the EP1 scalar transform with the real part of
Mathlib's negative-exponent transform, for every real-valued input. -/
theorem W11Audit.ep1_fourier_eq_mathlib (h : ℝ → ℝ) (u : ℝ) :
    EP1Upper.transform h u = (FourierTransform.fourier (fun x : ℝ => (h x : ℂ)) u).re := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  rfl

#print axioms W11Audit.ep1_fourier_eq_mathlib
