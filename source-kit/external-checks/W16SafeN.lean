module

public import W15Code

@[expose] public section

/-! A second executable route for the W15 rate. Two structural recursions
replace the bandwidth sum and the finite sum of prime block bounds. All
constants, guard conditions, and rounding conventions are unchanged. -/
namespace Work2.Arithmetic.CountBridge
open Rate

namespace SafeN

def sumFin : (n : ℕ) → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | n+1, f => f 0 + sumFin n (fun i => f i.succ)

theorem sumFin_eq (n : ℕ) (f : Fin n → ℚ) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
      rw [sumFin, Fin.sum_univ_succ, ih]

def sumRange (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => sumRange f n + f n

theorem sumRange_eq (f : ℕ → ℚ) (n : ℕ) :
    sumRange f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, Finset.sum_range_succ, ih]

def bandwidth {n : ℕ} (q : Fin n → ℚ) (D : ℕ) : ℚ :=
  sumFin n (fun i => |q i|+1/(D:ℚ))

theorem bandwidth_eq {n : ℕ} (q : Fin n → ℚ) (D : ℕ) : bandwidth q D = band q D := by
  unfold bandwidth band
  exact sumFin_eq _ _

def row (C : ℚ) : ℚ :=
  1 + 300*C^2 + 131072*C^4 + sumRange (diagLargeQ C) 9

theorem row_eq (C : ℚ) : row C = diagRowQ C := by
  rw [row, sumRange_eq, diagRowQ]

def logarithmic (K M : ℚ) : ℚ :=
  let C := 2*K
  let P := diagPairQ C (16*K)
  let R := row C
  let Q := 2^64 * (64 * R * R^8) + 2^64 * (8 * P * (R + P)^8)
  transfer K M + 16*C^4*Q

theorem logarithmic_eq (K M : ℚ) : logarithmic K M = logCost K M := by
  dsimp only [logarithmic]
  rw [row_eq]
  rfl

def physical : ℚ :=
  let cap := 2^64 * (row 32)^8
  let prime := 4*cap + 4*(204/25)^8
  let broad := 4*(2*(narrowWeilQ+32))^8 + 2^8*prime
  (4 + broad + 10000000000000 * (Nat.factorial 8:ℚ)) * 96

theorem physical_eq : physical = momentBoundQ := by
  unfold physical
  rw [row_eq]
  rfl

def floor (K M Δ τ : ℚ) : ℕ :=
  height τ (logarithmic K M) (offCost K Δ (width K M τ))

theorem floor_eq (K M Δ τ : ℚ) : floor K M Δ τ = ordinaryFloor K M Δ τ := by
  rw [floor, logarithmic_eq, ordinaryFloor]

end SafeN

def effectiveTensorModulusSafe (n : ℕ) (q : Fin n → ℚ) (D m : ℕ) : ℕ :=
  if 2 ≤ n ∧ n ≤ 4 ∧ 0 < D ∧ 0 < m ∧ SafeN.bandwidth q D < 2 then
    SafeN.floor (budget D) SafeN.physical (SafeN.bandwidth q D) (tol m)
  else 3^8

theorem effectiveTensorModulusSafe_eq :
    effectiveTensorModulusSafe = effectiveTensorModulus := by
  funext n q D m
  simp only [effectiveTensorModulusSafe, effectiveTensorModulus,
    SafeN.bandwidth_eq, SafeN.floor_eq, SafeN.physical_eq]

#print axioms effectiveTensorModulusSafe
#print axioms effectiveTensorModulusSafe_eq

end Work2.Arithmetic.CountBridge
