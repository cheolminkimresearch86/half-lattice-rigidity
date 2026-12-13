module

public import W15DiagConstants

@[expose] public section

/-! Constants uniform in each subset of a family of at most four labels.
D is the rational upper bound on the original aggregate bandwidth.
H bounds the L¹ norm of the derivative at integrationDepth D. -/
namespace Work2.Arithmetic

def primeOrdinaryQ (C C₁ : ℚ) : ℚ := 16 * C^4 * diagErrorQ C C₁

def primeOffQ (C D H : ℚ) : ℚ := 16 * C^4 * (2^(integrationDepth D) * H * (8*C)^4)

theorem primeOrdinaryQ_nonneg {C C₁ : ℚ} (hC : 1≤C) (h1 : 1≤C₁) :
    0 ≤ primeOrdinaryQ C C₁ := by
  have hh := diagErrorQ_nonneg hC h1
  unfold primeOrdinaryQ
  positivity

theorem primeOffQ_nonneg (D : ℚ) {C H : ℚ} (_hC : 1≤C) (hH : 0≤H) :
    0 ≤ primeOffQ C D H := by
  unfold primeOffQ
  positivity

#print axioms primeOrdinaryQ
#print axioms primeOffQ
#print axioms primeOrdinaryQ_nonneg
#print axioms primeOffQ_nonneg

end Work2.Arithmetic
