module

public import Work2.W9SchwartzTransfer
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Computable elementary modulus for the arbitrary-order logarithmic endpoint
error after an upper bound on its coefficient is supplied. -/
noncomputable section
open Set
namespace Work2.Arithmetic

def logNumerator (n : ℕ) : ℕ := 3*2^n*n.factorial

theorem log_power_majorant (n : ℕ) {V : ℝ} (hv : 1≤V) :
    (logFactor V)^n ≤ (logNumerator n:ℝ)*Real.sqrt V := by
  have hp : 0<V := by linarith
  have hL := logFactor_one hp.le
  have he := Real.pow_div_factorial_le_exp (logFactor V/2) (by linarith : 0≤logFactor V/2) n
  have hf : 0<(n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hx : Real.exp (logFactor V/2) ≤ 3*Real.sqrt V := by
    have hy : (Real.exp (logFactor V/2))^2 = Real.exp 1*(2+V) := by
      rw [←Real.exp_nat_mul];push_cast
      rw [show 2*(logFactor V/2)=1+Real.log (2+V) by unfold logFactor;ring,Real.exp_add,Real.exp_log (by linarith)]
    have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hh := mul_le_mul_of_nonneg_right h3 (show 0≤2+V by linarith)
    nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg V,Real.exp_pos (logFactor V/2)]
  have hh := (div_le_iff₀ hf).mp (he.trans hx)
  have hhn := mul_le_mul_of_nonneg_left hh (show 0≤(2:ℝ)^n by positivity)
  rw [←mul_pow,show 2*(logFactor V/2)=logFactor V by ring] at hhn
  apply hhn.trans_eq
  simp [logNumerator]; ring

/-- Integer cutoff for a prescribed rational majorant and positive rational tolerance. -/
def schwartzCutoffQ (n : ℕ) (D tolerance : ℚ) : ℕ :=
  ⌈max 1 (((logNumerator n:ℚ)*D/tolerance)^2)⌉₊

theorem schwartz_cutoff_spec (n : ℕ) (D tolerance : ℚ) (hD : 0≤D) (he : 0<tolerance) {V : ℝ}
    (hV : (schwartzCutoffQ n D tolerance:ℝ) ≤ V) :
    (D:ℝ)*(logFactor V)^n/V ≤ (tolerance:ℝ) := by
  have hh : ((max 1 (((logNumerator n:ℚ)*D/tolerance)^2):ℚ):ℝ)≤(schwartzCutoffQ n D tolerance:ℝ) := by
    exact_mod_cast Nat.le_ceil _
  have hm := hh.trans hV
  push_cast at hm
  have hv : 1≤V := (le_max_left _ _).trans hm
  have hD' : 0≤(D:ℝ) := by exact_mod_cast hD
  have he' : 0<(tolerance:ℝ) := by exact_mod_cast he
  have hroot := Real.sqrt_le_sqrt ((le_max_right _ _).trans hm)
  rw [Real.sqrt_sq (by positivity)] at hroot
  have hx := (div_le_iff₀ he').mp hroot
  apply (div_le_iff₀ (by linarith : 0<V)).mpr
  apply (mul_le_mul_of_nonneg_left (log_power_majorant n hv) hD').trans
  nlinarith [Real.sq_sqrt (by linarith : 0≤V),mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg V)]

#eval schwartzCutoffQ 4 1 (1/10)
#print axioms log_power_majorant
#print axioms schwartz_cutoff_spec
end Work2.Arithmetic
