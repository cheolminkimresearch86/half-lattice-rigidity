module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic

@[expose] public section

/-! Executable rational thresholds for the endpoint error and an off-diagonal
integration-by-parts depth. The counting constant and the separate test thresholds
still have to come from proofs about the actual zeros. -/
namespace Work2.Arithmetic

def integrationDepth (Δ : ℚ) : ℕ := ⌈(1+Δ/2)/(1-Δ/2)⌉₊ + 1

theorem integrationDepth_spec {Δ : ℚ} (hΔ : Δ < 2) :
    1+Δ/2 < (integrationDepth Δ : ℚ) * (1-Δ/2) := by
  have hd : 0 < 1-Δ/2 := by linarith
  apply (div_lt_iff₀ hd).mp
  unfold integrationDepth
  push_cast
  linarith [Nat.le_ceil ((1+Δ/2)/(1-Δ/2))]

def endpointThreshold (C M ε : ℚ) : ℕ :=
  Nat.ceil (max (2+2*M) ((32*C*(1+M)^2/ε)^2)) + 1

theorem endpointThreshold_spec {C M ε : ℚ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hε : 0 < ε)
    {V : ℝ} (hV : endpointThreshold C M ε ≤ V) :
    2*(M:ℝ) < V ∧ (C:ℝ)*(1+M)^2 * Real.log (2+V+M)^2 / V ≤ ε := by
  let K : ℝ := (C:ℝ)*(1+M)^2
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  have hm : (0:ℝ) ≤ M := by exact_mod_cast hM
  have hlo : (2+2*M:ℚ) < endpointThreshold C M ε := by
    unfold endpointThreshold; push_cast
    have := (le_max_left (2+2*M) ((32*C*(1+M)^2/ε)^2)).trans (Nat.le_ceil _)
    linarith
  have hhi : (32*C*(1+M)^2/ε)^2 < (endpointThreshold C M ε : ℚ) := by
    unfold endpointThreshold; push_cast
    have := (le_max_right (2+2*M) ((32*C*(1+M)^2/ε)^2)).trans (Nat.le_ceil _)
    linarith
  have hlo' : 2+2*(M:ℝ) < V := (show (2:ℝ)+2*(M:ℝ)<(endpointThreshold C M ε:ℝ) by exact_mod_cast hlo).trans_le hV
  have tmp : (32*(C:ℝ)*(1+(M:ℝ))^2/(ε:ℝ))^2 < (endpointThreshold C M ε : ℝ) := by exact_mod_cast hhi
  have hhi' : (32*K/(ε:ℝ))^2 ≤ V := by
    dsimp [K]; rw [← mul_assoc]; exact tmp.le.trans hV
  have hv : 0 < V := by linarith
  let x := 2+V+(M:ℝ)
  have hx : (1:ℝ) ≤ x := by dsimp [x]; linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog4 := Real.log_le_rpow_div (show 0 ≤ x by linarith) (by norm_num : (0:ℝ) < 1/4)
  have hlog2 := pow_le_pow_left₀ hlog hlog4 2
  have hxid : (x ^ (1/4:ℝ))^2 = Real.sqrt x := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith : 0≤x), Real.sqrt_eq_rpow]
    norm_num
  have hb : Real.log x ^2 ≤ 16 * Real.sqrt x := by
    rw [← hxid]; nlinarith
  have hr : Real.sqrt x ≤ 2*Real.sqrt V := by
    have hsq := Real.sq_sqrt (show 0 ≤ x by linarith)
    have hvq := Real.sq_sqrt hv.le
    have hxx : x ≤ 2*V := by dsimp [x]; linarith
    nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg V]
  have ht : 32*K/(ε:ℝ) ≤ Real.sqrt V := (Real.le_sqrt (by positivity) hv.le).mpr hhi'
  have het := (div_le_iff₀ hε').mp ht
  refine ⟨by linarith, (div_le_iff₀ hv).mpr ?_⟩
  change K * Real.log x ^2 ≤ _
  calc
    _ ≤ K*(16*(2*Real.sqrt V)) := mul_le_mul_of_nonneg_left (hb.trans (by linarith)) hk
    _ ≤ (ε:ℝ)*V := by
      have h := mul_le_mul_of_nonneg_right het (Real.sqrt_nonneg V)
      nlinarith [congrArg (fun r : ℝ => (ε:ℝ)*r) (Real.sq_sqrt hv.le)]

end Work2.Arithmetic
