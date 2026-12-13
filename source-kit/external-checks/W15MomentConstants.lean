module

public import W15DiagConstants
public import Work2.W14BumpRate

@[expose] public section

/-! The narrow-test constants for the independent physical moment estimate. -/
namespace Work2.Arithmetic.CountBridge

def hardPrimeQ : ℚ := 4*diagCapQ 32 + 4*(204/25)^8

def narrowWeilQ : ℚ := 4200 * (2 * Cutoffs.decayBudgetQ 4 (1/800))

def broadEighthQ : ℚ := 4*(2*(narrowWeilQ+32))^8 + 2^8*hardPrimeQ

def momentBoundQ : ℚ := (4 + broadEighthQ + 10000000000000 * (Nat.factorial 8:ℚ)) * 96

theorem hardPrimeQ_nonneg : 0≤hardPrimeQ := by
  have h := diagCapQ_nonneg (show (1:ℚ)≤32 by norm_num)
  exact add_nonneg (mul_nonneg (by norm_num) h) (by positivity)

theorem narrowWeilQ_nonneg : 0≤narrowWeilQ := by
  exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Cutoffs.decayBudgetQ_nonneg _ _))

theorem broadEighthQ_nonneg : 0≤broadEighthQ := by
  have hp := hardPrimeQ_nonneg
  have hw := narrowWeilQ_nonneg
  unfold broadEighthQ
  positivity

theorem momentBoundQ_one : 1 ≤ momentBoundQ := by
  have h : 0 ≤ (Nat.factorial 8:ℚ) := by positivity
  unfold momentBoundQ
  linarith [broadEighthQ_nonneg]

#print axioms momentBoundQ
#print axioms momentBoundQ_one
end Work2.Arithmetic.CountBridge
