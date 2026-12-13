module

public import W15Envelope
public import W15MomentConstants
public import W15Smooth
public import W14SingleRate

meta import W15Envelope
meta import W15MomentConstants
meta import W15Smooth
meta import W14SingleRate

@[expose] public section

/-! Numerical definitions are total and use exact rational arithmetic.
Only invalid-domain guard branches are evaluated in this file. -/
namespace Work2.Arithmetic
namespace Rate

def band {n : ℕ} (q : Fin n → ℚ) (D : ℕ) : ℚ := ∑ i, (|q i|+1/(D:ℚ))
def budget (D : ℕ) : ℚ := 1 + Cutoffs.decayBudgetQ 4 (1/(D:ℚ))
def tol (m : ℕ) : ℚ := 1/((occLoss:ℚ)*m)
def alpha (K M τ : ℚ) : ℚ := τ/(8*(square K M + 1))
def width (K M τ : ℚ) : ℚ :=
  min (1/4) (τ/(8*((alpha K M τ)⁻¹ + rough K M + 1)))
def offCost (K Δ η : ℚ) : ℚ :=
  primeOffQ (2*K) Δ (EffectiveCutoff.jetCost (integrationDepth Δ) η)
def height (τ L B : ℚ) : ℕ :=
  max (3^8) (max (3^⌈8*L/τ⌉₊) ⌈8*B/τ⌉₊)
def ordinaryFloor (K M Δ τ : ℚ) : ℕ :=
  height τ (logCost K M) (offCost K Δ (width K M τ))
end Rate

namespace CountBridge
open Rate

def effectiveTensorModulus (n : ℕ) (q : Fin n → ℚ) (D m : ℕ) : ℕ :=
  if 2 ≤ n ∧ n ≤ 4 ∧ 0 < D ∧ 0 < m ∧ band q D < 2 then
    ordinaryFloor (budget D) momentBoundQ (band q D) (tol m)
  else 3^8

def effectiveV0 (ε : ℚ) : ℕ := singleRateFloor ε effectiveTensorModulus

#eval effectiveTensorModulus 2 (fun _ => 0) 0 1
#eval effectiveTensorModulus 4 (fun _ => 0) 2 1
#eval effectiveTensorModulus 3 (fun _ => 0) 16 0
#eval effectiveTensorModulus 5 (fun _ => 0) 16 1
#print axioms effectiveTensorModulus
#print axioms effectiveV0
end CountBridge
end Work2.Arithmetic
