module

public import Work2.W8ExplicitVariance

@[expose] public section

/-! A common rational discrepancy budget for all seventeen strict tests. -/
noncomputable section
namespace Work2.W8
open Quantitative

def familyAccuracy (t : ℝ) : ℝ := t^8/10^18

theorem familyAccuracy_pos {t : ℝ} (ht : 0<t) : 0<familyAccuracy t := by unfold familyAccuracy;positivity

theorem uniform_scale_upper {t : ℝ} (ht : 0<t) (hu : t≤1) :
    Rscale t ≤ 160000/t^3 := by
  have hd := Real.rpow_le_rpow_of_exponent_ge ht hu (show (-2:ℝ)≤ -(9/8:ℝ) by norm_num)
  have he := Real.rpow_le_rpow_of_exponent_ge ht hu (show (-1:ℝ)≤ -(3/16:ℝ) by norm_num)
  rw [Real.rpow_neg ht.le (2:ℝ),Real.rpow_two] at hd
  rw [Real.rpow_neg_one] at he
  calc
    Rscale t ≤ (16*(10^4*(t^2)⁻¹))*t⁻¹ := by unfold Rscale Lscale; gcongr
    _ = _ := by field_simp <;> ring

theorem triple_accuracy_lower {t : ℝ} (ht : 0<t) (hu : t≤1) :
    familyAccuracy t ≤ (t/(5120*(Rscale t)^2))/2 := by
  have HR := uniform_scale_upper ht hu
  have hR : 0<Rscale t := by unfold Rscale Lscale;positivity
  have hA := (familyAccuracy_pos ht).le
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    familyAccuracy t*2*(5120*(Rscale t)^2) ≤ familyAccuracy t*2*(5120*(160000/t^3)^2) := by gcongr
    _ = (262144/1000000000)*t^2 := by unfold familyAccuracy;field_simp <;> ring
    _ ≤ t := by nlinarith [mul_le_mul_of_nonneg_left hu ht.le,sq_nonneg t]

theorem family_accuracy_budgets {t : ℝ} (ht : 0<t) (hu : t≤1/16) :
    let L := Lscale t
    familyAccuracy t ≤ 1 ∧ familyAccuracy t ≤ t^2/400 ∧ familyAccuracy t ≤ t/200 ∧
    familyAccuracy t ≤ L^2*t^2/200/3 ∧ familyAccuracy t ≤ L*t/8/3 ∧
    familyAccuracy t ≤ pairCutoffBudget t L (Cutoffs.innerPolynomial t ht)/3 ∧
    familyAccuracy t ≤ diagramCutoffBudget t L/3 := by
  let L := Lscale t
  have hu' : t≤1 := by linarith
  have h1 : 1≤L := ((one_le_div₀ ht).2 (by linarith : t≤10^4)).trans (Lscale_lower ht hu')
  have hLp : 0<L := zero_lt_one.trans_le h1
  have hL2 : 1≤L^2 := one_le_pow₀ h1
  have k := pow_le_pow_of_le_one ht.le hu' (by decide : 2≤8)
  have he : t^2≤t := by nlinarith [mul_le_mul_of_nonneg_left hu' ht.le]
  let m := refMean QuantWindows.v (Cutoffs.innerPolynomial t ht) L
  have hm := QuantWindows.inner_reference_mean ht hu h1
  have hm0 : 0≤m := hm.1
  have hfrac : 1/(4*L)≤1/4 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hm1 : |m|≤1 := by rw [abs_of_nonneg hm0];dsimp only [m];linarith [hm.2]
  have mlo : L*t/32≤pairCutoffBudget t L (Cutoffs.innerPolynomial t ht) := by
    unfold pairCutoffBudget
    exact div_le_div_of_nonneg_left (mul_nonneg hLp.le ht.le) (by positivity) (by change 16*(|m|+1) ≤ _;linarith)
  have h2 := mul_le_mul_of_nonneg_right hL2 (sq_nonneg t)
  have h3 := mul_le_mul_of_nonneg_right h1 ht.le
  have h4 := mul_le_mul_of_nonneg_right hL2 ht.le
  change familyAccuracy t ≤ 1 ∧ familyAccuracy t ≤ t^2/400 ∧ familyAccuracy t ≤ t/200 ∧
    familyAccuracy t ≤ L^2*t^2/200/3 ∧ familyAccuracy t ≤ L*t/8/3 ∧
    familyAccuracy t ≤ pairCutoffBudget t L (Cutoffs.innerPolynomial t ht)/3 ∧
    familyAccuracy t ≤ diagramCutoffBudget t L/3
  unfold familyAccuracy diagramCutoffBudget
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg t]

#print axioms triple_accuracy_lower
#print axioms family_accuracy_budgets
end Work2.W8
