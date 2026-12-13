module

public import Work2.MimicComponents
public import Work2.ErgodicConclusion
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

@[expose] public section

/-! All lag coefficients of the actual occupation mixture in Proposition 1. -/
noncomputable section
open MeasureTheory
namespace Work2.Sharpness

private theorem bound_component (c : Component) (j : ℤ) : |componentCov c j| ≤ 1 := by
  cases c with
  | inl i =>
    fin_cases i
    · change |componentCov (.inl 0) j| ≤ 1
      rw [componentCov_C,abs_le]
      simp only [parity]; split_ifs <;> norm_num
    · change |componentCov (.inl 1) j| ≤ 1
      rw [componentCov_B,abs_le]; split_ifs <;> norm_num
    · change |componentCov (.inl 2) j| ≤ 1
      rw [componentCov_P,abs_le]; simp only [parity]; split_ifs <;> norm_num
  | inr n =>
    rw [componentCov_J,abs_le]; split_ifs <;> norm_num

theorem covariance_mixture (j : ℤ) : occupationCov latticeLaw j =
    (1/16)*componentCov (.inl 0) j + (2/16)*componentCov (.inl 1) j +
      (1/16)*componentCov (.inl 2) j + ∑' n, dimerWeight n * componentCov (.inr n) j := by
  let f : SampleSpace → ℝ := fun a => ((sample a 0 : ℝ)-1/2)*((sample a j:ℝ)-1/2)
  have he := (measurable_siteFluctuation 0).mul (measurable_siteFluctuation j)
  have hf : Integrable f sourceLaw := (integrable_const (μ := sourceLaw) (4 : ℝ)).mono'
    (he.comp measurable_sample).aestronglyMeasurable (.of_forall (fun a => by
      have h (k : ℤ) : |(sample a k:ℝ)-1/2| ≤ 2 := by
        have hi : (sample a k:ℝ) ≤ 2 := by exact_mod_cast readSite_le_two _ _ k _
        rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (sample a k)]
      change |((sample a 0:ℝ)-1/2)*((sample a j:ℝ)-1/2)| ≤ 4
      rw [abs_mul]
      exact (mul_le_mul (h 0) (h j) (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  have hi : Integrable (fun c => componentCov c j) componentChoice.toMeasure :=
    (integrable_const (μ := componentChoice.toMeasure) (1 : ℝ)).mono'
      (measurable_of_countable _).aestronglyMeasurable (.of_forall (fun c => bound_component c j))
  have hs : Summable (fun n => dimerWeight n * componentCov (.inr n) j) := by
    apply Summable.of_norm_bounded dimerWeight_hasSum.summable
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (dimerWeight_pos n)]
    simpa using mul_le_mul_of_nonneg_left (bound_component (.inr n) j) (dimerWeight_pos n).le
  calc
    occupationCov latticeLaw j = ∫ a, f a ∂sourceLaw :=
      integral_map measurable_sample.aemeasurable he.aestronglyMeasurable
    _ = ∫ c, componentCov c j ∂componentChoice.toMeasure := by
      rw [sourceLaw,integral_prod_symm _ hf,integral_prod_symm _ hf.integral_prod_right]
      apply integral_congr_ae
      filter_upwards with c
      rw [integral_fintype Integrable.of_finite]
      simp only [f,sample,componentCov,centered_product_fixed]
      simp [Measure.real,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        Work2.Sharpness.uniformPMF_apply, smul_eq_mul, div_eq_mul_inv,mul_comm]
    _ = ∑' c, selectionWeight c * componentCov c j := by
      rw [componentChoice.integral_eq_tsum _ hi]
      apply tsum_congr
      intro c
      change (ENNReal.ofReal (selectionWeight c)).toReal * _ = _
      rw [ENNReal.toReal_ofReal (selectionWeight_pos c).le]
    _ = _ := by
      let g := fun c : Component => selectionWeight c * componentCov c j
      have h₁ : Summable (g ∘ Sum.inl) := (hasSum_fintype _).summable
      have h₂ : Summable (g ∘ Sum.inr) := hs
      change ∑' c, g c = _
      rw [h₁.tsum_sum h₂,tsum_fintype,Fin.sum_univ_three]
      dsimp [g]
      norm_num [selectionWeight,show (0:Fin 3) ≠ 1 by decide,show (2:Fin 3) ≠ 1 by decide]

private theorem positive_odd_square (n : ℕ) :
    (halfSine (2*(n:ℤ)+1))^2 = triangleWeight n := by
  have hx : (((2*(n:ℤ)+1:ℤ):ℝ)/2) ≠ 0 := by positivity
  rw [halfSine,sineKernel_of_ne_zero hx,div_pow]
  push_cast
  have harg : Real.pi * ((2*(n:ℝ)+1)/2) = Real.pi/2 + n*Real.pi := by ring
  have hcos : Real.cos (Real.pi*((2*(n:ℝ)+1)/2)) = 0 := by
    rw [harg,Real.cos_add_nat_mul_pi,Real.cos_pi_div_two,mul_zero]
  have h := Real.sin_sq_add_cos_sq (Real.pi*((2*(n:ℝ)+1)/2))
  simp only [hcos,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  rw [h]
  unfold triangleWeight
  push_cast
  field_simp
  ring

private theorem even_tail (j : ℤ) (hj : j≠0) (he : j%2=0) :
    (∑' n, dimerWeight n * componentCov (.inr n) j) = 0 := by
  have hz (n : ℕ) : componentCov (.inr n) j = 0 := by
    rw [componentCov_J,if_neg hj,if_neg]; omega
  simp [hz]

private theorem odd_tail (n : ℕ) :
    (∑' k, dimerWeight k * componentCov (.inr k) (2*(n:ℤ)+1)) = -dimerWeight n/8 := by
  rw [tsum_eq_single n]
  · rw [componentCov_J, if_neg (by omega), if_pos (Or.inl rfl)]
    ring
  · intro k hk
    rw [componentCov_J, if_neg (by omega),if_neg (by omega),mul_zero]

theorem mimic_covariance (j : ℤ) :
    occupationCov latticeLaw j = referenceCov j + parity j/32 := by
  wlog hj : 0 ≤ j generalizing j
  · have h := this (-j) (by omega)
    have hp : parity (-j) = parity j := by simp [parity]
    simpa [occupationCov_even latticeLaw (fun i => by simpa [add_comm] using latticeLaw_shift i),
      referenceCov,hp] using h
  rw [covariance_mixture,componentCov_C,componentCov_B,componentCov_P]
  by_cases hz : j=0
  · subst j
    have h : (∑' n, dimerWeight n * componentCov (.inr n) 0) = (3/4)*(1/4) := by
      simp only [componentCov_J,if_true]
      exact (dimerWeight_hasSum.mul_right (1/4)).tsum_eq
    norm_num [h,referenceCov,parity]
  by_cases he : j%2=0
  · rw [even_tail j hz he,referenceCov,halfSine_even_zero j hz he]
    simp only [parity,he,if_true,if_neg hz]
    split_ifs <;> norm_num <;> omega
  · obtain ⟨n,hn⟩ : ∃ n : ℕ, j=2*(n:ℤ)+1 := ⟨(j/2).toNat,by omega⟩
    subst j
    rw [odd_tail,referenceCov,positive_odd_square,dimerWeight]
    simp only [parity]
    split_ifs <;> first | omega | ring

private theorem parity_nat (i : ℕ) : parity (i:ℤ) = (-1:ℝ)^i := by
  rcases Nat.even_or_odd i with h|h
  · obtain ⟨k,hk⟩ := h
    rw [hk,←two_mul,pow_mul]
    simp [parity]
  · obtain ⟨k,hk⟩ := h
    rw [hk,pow_succ,pow_mul]
    simp [parity]

theorem mimic_pair_formula : Windows.PairCovarianceFormula latticeLaw (1/16) := by
  intro i j
  have h := occupationCov_lag latticeLaw (fun i => by simpa [add_comm] using latticeLaw_shift i)
    (i:ℤ) (j:ℤ)
  change (∫ N, siteFluctuation (i:ℤ) N * siteFluctuation (j:ℤ) N ∂latticeLaw) = _
  rw [←h,mimic_covariance,referenceCov]
  have hp : parity ((j:ℤ)-i) = parity (i:ℤ)*parity (j:ℤ) := by
    simp only [parity]
    split_ifs <;> first | omega | norm_num
  rw [hp,parity_nat,parity_nat]
  split_ifs <;> first | omega | ring

#print axioms mimic_pair_formula
#print axioms covariance_mixture
#print axioms mimic_covariance
end Work2.Sharpness
