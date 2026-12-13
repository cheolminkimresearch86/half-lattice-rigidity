module

public import W14CellCounts
public import W14CellShift
public import W14CellProbe
public import W14CellIntegral
public import Work2.W14CellFactorial

@[expose] public section

/-! The finite-height moment bound itself follows from one zero-frequency
instance of the very same tensor modulus. No numerical moment oracle. -/
open Set MeasureTheory
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.Model Work2.Quantitative

def physicalCapQ (n : ℕ) : ℚ :=
  (((zeroCellCap n (cellProbeCap n) : ℚ) + 10000000000000 * (n.factorial:ℚ))*96)^n

def physicalFloor (N : (n : ℕ) → (Fin n → ℚ) → ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  max (3^8) (N n 0 64 1)

theorem physical_cap_from_tensor (rh : RiemannHypothesis)
    (N : (n : ℕ) → (Fin n → ℚ) → ℕ → ℕ → ℕ)
    {n : ℕ} (hn : 2≤n) (hn' : n≤4) (hN : TensorModulusSpec rh n (N n))
    {T : ℝ} (ht : (physicalFloor N n:ℝ)≤T) :
    physicalMeanWeight (actual_normalizedCounting rh) n T ≤ (physicalCapQ n:ℝ) := by
  unfold physicalFloor at ht
  have hu : (N n 0 64 1:ℝ) ≤ T := (Nat.cast_le.mpr (le_max_right _ _)).trans ht
  have hs : (3:ℝ)^8 ≤ T := by
    refine le_trans ?_ ht
    exact_mod_cast (le_max_left (3^8:ℕ) (N n 0 64 1))
  have ht2 : 2≤T := by linarith
  have ht1 : 1<T := by linarith
  have hx := Real.log_le_log (by norm_num : 0<(3:ℝ)^8) hs
  rw [Real.log_pow] at hx
  have hl : 1≤Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  norm_num at hx
  have hL : 2*Real.pi≤Real.log T := by linarith [Real.pi_lt_four]
  have ha : 1 ≤ Real.log T/(2*Real.pi) := (le_div_iff₀ (by positivity)).mpr (by simpa using hL)
  have hM := zero_cell_integral (by omega : 1≤n) (actual_normalizedCounting rh) (cellProbe n) ht1
    (fun s => scaled_cell_factorial _ ht1 s (cellProbe n) cellProbe_nonneg cellProbe_lower)
    (cellProbe_physical rh hn' hN hu)
  have hcell := actual_shifted_cell_moment rh (by omega : 1≤n) ha ht2
    (by linarith) (by positivity) hM
  have hbound := finite_physical_weight _ (by omega : 0<n) (by positivity) ht1 hL hcell
  unfold physicalCapQ
  push_cast
  exact hbound

def singleRateFloor (ε : ℚ) (N : (n : ℕ) → (Fin n → ℚ) → ℕ → ℕ → ℕ) : ℕ :=
  tensorPeriodFloor ε physicalCapQ (physicalFloor N) N

/-- Conditional algorithm specification. The sole extra input is displayed. -/
theorem rational_corollary_from_single_rate (rh : RiemannHypothesis) (d : ℝ)
    (hd : 0<d) (hd' : d<1/2) (ε : ℚ) (he : 0<ε)
    (N : (n : ℕ) → (Fin n → ℚ) → ℕ → ℕ → ℕ)
    (hN : ∀ n, 2≤n → n≤4 → TensorModulusSpec rh n (N n))
    {V : ℝ} (hV : (singleRateFloor ε N:ℝ)≤V) :
    let h := actual_normalizedCounting rh
    let M := corollaryM ε
    let δ := radius M d
    (ε:ℝ)≤fullShortDensity h d V →
      M⁻¹^2≤fullDefectDensity h M δ V ∧ M⁻¹^2≤fullDefectDensity h (2*M) (δ/2) V :=
  rational_corollary_from_tensor_rates rh d hd hd' ε he physicalCapQ (physicalFloor N) N
    (fun n hl hu _ ht => physical_cap_from_tensor rh N hl hu (hN n hl hu) ht) hN hV

#print axioms physical_cap_from_tensor
#print axioms singleRateFloor
#print axioms rational_corollary_from_single_rate
end Work2.Arithmetic.CountBridge
