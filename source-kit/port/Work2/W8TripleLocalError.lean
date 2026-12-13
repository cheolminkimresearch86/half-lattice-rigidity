module

public import Work2.W8TripleWitness
public import Work2.W8RobustDensity

@[expose] public section

/-! Quantitative local error for the contracted three-point sinc kernel and its two tapers. -/
noncomputable section
open MeasureTheory Set Classical
open scoped ENNReal
namespace Work2.W8
open Model Cutoffs

private theorem product_step {x y u v : ℝ} (hx : |x| ≤ 1) (hv : |v| ≤ 1) :
    |x*y-u*v| ≤ |x-u|+|y-v| := by
  rw [show x*y-u*v=(x-u)*v+x*(y-v) by ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left hv (abs_nonneg (x-u)),
    mul_le_mul_of_nonneg_right hx (abs_nonneg (y-v))]

private theorem sinc_contract_error {r : ℝ} (hr : r≤1) (x : ℝ) :
    |sineKernel x-sineKernel (r*x)| ≤ 2*(1-r)*|x| := by
  have H := sinc_global_lipschitz x (r*x)
  rw [show x-r*x=(1-r)*x by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr)] at H
  rw [mul_assoc]
  exact H.trans (mul_le_mul_of_nonneg_right (show Real.pi/2 ≤ 2 by linarith [Real.pi_lt_four]) (mul_nonneg (sub_nonneg.mpr hr) (abs_nonneg x)))

private theorem taper_error {a : ℝ} (ha : 0≤a) (x : ℝ) :
    |1-chi (a*x)| ≤ 8*a*|x| := by
  have H := chi_error (a*x)
  rw [abs_mul,abs_of_nonneg ha] at H
  rw [mul_assoc]
  exact H.trans (mul_le_mul_of_nonneg_right (show 2*Real.pi ≤ 8 by linarith [Real.pi_lt_four]) (mul_nonneg ha (abs_nonneg x)))

private theorem abs_in_gap {k : ℤ} {K : ℕ} (hk : k.natAbs ≤ K) {x : ℝ} (hx : x ∈ Ico (k:ℝ) (k+1)) :
    |x| ≤ (K:ℝ)+1 := by
  have h : |(k:ℝ)| ≤ (K:ℝ) := by
    simpa only [Nat.cast_natAbs,Int.cast_abs] using! (show (k.natAbs:ℝ) ≤ (K:ℝ) by exact_mod_cast hk)
  have H := abs_le.mp h
  apply abs_le.mpr
  exact ⟨by linarith [hx.1,H.1],by linarith [hx.2,H.2]⟩

theorem triple_small_cell_error {K : ℕ} {r a : ℝ} (hr : r≤1) (ha : 0≤a)
    (p : ℤ×ℤ) {z : Coordinates 2} (hz : z∈gapCell p) (hk : max p.1.natAbs p.2.natAbs < K) :
    |targetTriple z - probeTriple r a z| ≤ 16*((K:ℝ)+1)*(1-r+a) := by
  let u := z 0
  let v := z 1
  let S := sineKernel
  let C := fun t => chi (a*t)
  have hu : |u|≤(K:ℝ)+1 := abs_in_gap ((le_max_left ..).trans hk.le) hz.1
  have hv : |v|≤(K:ℝ)+1 := abs_in_gap ((le_max_right ..).trans hk.le) hz.2
  have hd : |u-v|≤2*((K:ℝ)+1) := by linarith [abs_sub u v]
  have hS : ∀ t, |S t|≤1 := abs_sineKernel_le_one
  have hC : ∀ t, |C t|≤1 := fun t => (abs_of_nonneg (chi_nonneg _)).trans_le (chi_le_one _)
  have hpair : |S u*S v| ≤ 1 := by rw [abs_mul]; nlinarith [mul_le_mul (hS u) (hS v) (abs_nonneg _) (by norm_num)]
  have htri : |S u*S v*S (u-v)| ≤ 1 := by rw [abs_mul];nlinarith [mul_le_mul hpair (hS (u-v)) (abs_nonneg _) (by norm_num)]
  have hcuts : |C u*C v|≤1 := by rw [abs_mul];nlinarith [mul_le_mul (hC u) (hC v) (abs_nonneg _) (by norm_num)]
  have e₁ := product_step (hS u) (hS (r*v)) (u:=S (r*u)) (y:=S v)
  have e₂ := product_step hpair (hS (r*(u-v))) (u:=S (r*u)*S (r*v)) (y:=S (u-v))
  have e₃ := product_step (by norm_num : |(1:ℝ)|≤1) (hC v) (u:=C u) (y:=1)
  have e₄ := product_step htri hcuts (u:=S (r*u)*S (r*v)*S (r*(u-v))) (y:=1)
  simp only [mul_one] at e₃ e₄
  change |S u*S v*S (u-v) - (S (r*u)*S (r*v)*S (r*u-r*v))*(C u*C v)| ≤ _
  rw [←mul_sub]
  have hs (t) := sinc_contract_error hr t
  have ht (t) := taper_error ha t
  change ∀ t, |S t-S (r*t)| ≤ 2*(1-r)*|t| at hs
  change ∀ t, |1-C t| ≤ 8*a*|t| at ht
  have hscale : 0 ≤ 2*(1-r) := by linarith
  have hrest : 0 ≤ 8*a := by linarith
  nlinarith [hs u,hs v,hs (u-v),ht u,ht v,
    mul_le_mul_of_nonneg_left hu hscale,mul_le_mul_of_nonneg_left hv hscale,
    mul_le_mul_of_nonneg_left hd hscale,mul_le_mul_of_nonneg_left hu hrest,
    mul_le_mul_of_nonneg_left hv hrest,
    mul_nonneg (show 0 ≤ 1-r by linarith) (show 0 ≤ (K:ℝ)+1 by positivity)]

theorem triple_any_cell_error {r : ℝ} (hr : 1/2≤r) (a : ℝ) (p : ℤ×ℤ)
    {z : Coordinates 2} (hz : z∈gapCell p) :
    |targetTriple z - probeTriple r a z| ≤ 432*gridTriple p := by
  have h : 0≤gridTriple p := by
    unfold gridTriple
    exact mul_nonneg (mul_nonneg (gridWeight_pos _).le (gridWeight_pos _).le) (gridWeight_pos _).le
  linarith [abs_sub (targetTriple z) (probeTriple r a z), target_cell_bound p hz,probe_cell_bound hr a p hz]

#print axioms triple_small_cell_error
#print axioms triple_any_cell_error
end Work2.W8
