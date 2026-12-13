module

public import Work2.W13PrimeMoment
public import Work2.W13PhysicalProduct

@[expose] public section

/-! Uniform executable constants for the prime diagonal bounds, using a
single partition estimate for all orders up to eight. -/
open Finset
namespace Work2.Arithmetic

def diagLargeQ (C : ℚ) (r : ℕ) : ℚ :=
  C^r * ((8:ℚ)^r*r.factorial*2^(r+1)*(2*(2*(r:ℚ))^r))

def diagRowQ (C : ℚ) : ℚ :=
  1 + 300*C^2 + 131072*C^4 + ∑ r ∈ range 9, diagLargeQ C r

def diagCapQ (C : ℚ) : ℚ := 2^64 * (diagRowQ C)^8

def diagPairQ (C C₁ : ℚ) : ℚ := 1896*C*C₁

def diagErrorQ (C C₁ : ℚ) : ℚ :=
  2^64 * (64 * diagRowQ C * (diagRowQ C)^8) +
  2^64 * (8 * diagPairQ C C₁ * (diagRowQ C + diagPairQ C C₁)^8)

theorem diagLargeQ_nonneg {C : ℚ} (hC : 1≤C) (r : ℕ) :
    0 ≤ diagLargeQ C r := by
  have : 0<C := by linarith
  unfold diagLargeQ
  positivity

theorem diagRowQ_ge {C : ℚ} (hC : 1≤C) :
    1 + 300*C^2 + 131072*C^4 ≤ diagRowQ C :=
  le_add_of_nonneg_right (sum_nonneg fun r _ => diagLargeQ_nonneg hC r)

theorem diagRowQ_one {C : ℚ} (hC : 1≤C) : 1 ≤ diagRowQ C :=
  (le_add_of_nonneg_right (by positivity : 0≤300*C^2)).trans
    ((le_add_of_nonneg_right (by positivity : 0≤131072*C^4)).trans (diagRowQ_ge hC))

theorem diagCapQ_nonneg {C : ℚ} (hC : 1≤C) : 0 ≤ diagCapQ C := by
  have h := diagRowQ_one hC
  unfold diagCapQ
  positivity

theorem diagErrorQ_nonneg {C C₁ : ℚ} (hC : 1≤C) (hC₁ : 1≤C₁) :
    0 ≤ diagErrorQ C C₁ := by
  have h : 0 < diagRowQ C := lt_of_lt_of_le zero_lt_one (diagRowQ_one hC)
  have : 0<C := by linarith
  have : 0<C₁ := by linarith
  unfold diagErrorQ diagPairQ
  positivity

#print axioms diagCapQ
#print axioms diagErrorQ
#print axioms diagCapQ_nonneg
#print axioms diagErrorQ_nonneg
end Work2.Arithmetic
