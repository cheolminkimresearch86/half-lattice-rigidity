module

public import Work2.W9SharpLimit

@[expose] public section

/-! Explicit endpoint thresholds once a rational unit-count majorant is supplied. -/
noncomputable section
open Set
namespace Work2.Arithmetic
open Work2.W10

theorem log_square_majorant {V : ℝ} (hV : 2≤V) :
    (1+Real.log (2+V))^2 ≤ 32*Real.sqrt V := by
  have hu : 1≤2+V := by linarith
  have hpos : 0<2+V := by linarith
  let u := Real.sqrt (2+V)
  let v := Real.sqrt u
  have hu0 : 0<u := Real.sqrt_pos.mpr hpos
  have hv0 : 0<v := Real.sqrt_pos.mpr hu0
  have huv := Real.log_sqrt hpos.le
  have hvu := Real.log_sqrt hu0.le
  have hlog := Real.log_le_sub_one_of_pos hv0
  have h4 : 1+Real.log (2+V) ≤ 4*v := by dsimp [u,v] at *;linarith
  have h2 := pow_le_pow_left₀ (by linarith [Real.log_nonneg hu] : 0≤1+Real.log (2+V)) h4 2
  have hs : u≤2*Real.sqrt V := by
    have hv := Real.sq_sqrt (by linarith : 0≤V)
    have hu' : u^2=2+V := Real.sq_sqrt hpos.le
    nlinarith [Real.sqrt_nonneg V,hu0.le]
  have hv : v^2=u := Real.sq_sqrt hu0.le
  nlinarith

theorem endpoint_error_small {K eps V : ℝ} (hK : 0≤K) (he : 0<eps) (hV : 2≤V)
    (hcut : (32*K/eps)^2≤V) :
    K*(1+Real.log (2+V))^2/V ≤ eps := by
  have hv : 0<V := by linarith
  have hroot := Real.sqrt_le_sqrt hcut
  rw [Real.sqrt_sq (by positivity)] at hroot
  have hb := (div_le_iff₀ he).mp hroot
  apply (div_le_iff₀ hv).mpr
  calc _ ≤ K*(32*Real.sqrt V) := mul_le_mul_of_nonneg_left (log_square_majorant hV) hK
       _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg V), Real.sq_sqrt hv.le]

/-- Computable positive rational endpoint data to natural-number cutoff. -/
def endpointCutoffQ (C M eps : ℚ) : ℕ :=
  ⌈max (2*M+1) (max 2 ((32*(3*(8*C*(1+M)^2)^2)/eps)^2))⌉₊

theorem endpoint_cutoff_spec (h : normalizedCounting) (C M eps : ℚ) (hC : 0≤C)
    (hM : 0≤M) (he : 0<eps)
    (hg : ∀ u : ℝ, (((ordinates h).signedClosed u (u+1)).card:ℝ) ≤ C*(1+Real.log (2+|u|)))
    {V : ℝ} (hV : (endpointCutoffQ C M eps:ℝ)≤V) (s : Set ℝ)
    (hs : MeasurableSet s) (hgap : ∀ x∈s,|x|≤M) :
    |periodicIntensity V s-((ordinates h).trueCount V M s:ℝ)/V| ≤ eps := by
  let T := max (2*M+1) (max 2 ((32*(3*(8*C*(1+M)^2)^2)/eps)^2))
  have ht : (T:ℝ) ≤ (endpointCutoffQ C M eps:ℝ) := by
    exact_mod_cast Nat.le_ceil T
  have ht' := ht.trans hV
  dsimp [T] at ht'
  push_cast at ht'
  have hM' : 2*(M:ℝ)<V := by linarith [(le_max_left _ _).trans ht']
  have hC' : 0≤(C:ℝ) := by exact_mod_cast hC
  have hM'' : 0≤(M:ℝ) := by exact_mod_cast hM
  have hε' : 0<(eps:ℝ) := by exact_mod_cast he
  apply (sharp_endpoint_with_constant h C hC' hg M hM'' V hM' s hs hgap).trans
  exact endpoint_error_small (by positivity) hε' ((le_max_left _ _).trans ((le_max_right _ _).trans ht'))
    ((le_max_right _ _).trans ((le_max_right _ _).trans ht'))

#eval endpointCutoffQ 1 1 1
#print axioms endpoint_cutoff_spec
end Work2.Arithmetic
