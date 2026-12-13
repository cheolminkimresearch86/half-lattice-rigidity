module

public import Work2.StrictPairInversion
public import Work2.Conclusion

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! The sine reference and the process factorial series gain the same single
diagonal occurrence. The half-grid Poisson identity and the strict cardinal
inversion then give the manuscript covariance with its actual collision mass. -/

open MeasureTheory Set SchwartzMap
namespace Work2

private theorem subtract_sample_zero (a : ℤ → ℝ) {M : ℝ} (hM : ∀ j, |a j| ≤ M)
    (f : SchwartzMap ℝ ℂ) :
    (∑' j : ℤ, (((a j - (if j=0 then 1 else 0) : ℝ) : ℂ)) * f ((j:ℝ)/2)) =
      (∑' j : ℤ, (a j : ℂ) * f ((j:ℝ)/2)) - f 0 := by
  have hs : Summable (fun j : ℤ => (a j : ℂ) * f ((j:ℝ)/2)) := by
    apply Summable.of_norm_bounded ((summable_half_samples f).norm.mul_left M)
    intro j
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM j) (norm_nonneg _)
  have h (j : ℤ) : (((a j - (if j=0 then 1 else 0) : ℝ) : ℂ)) * f ((j:ℝ)/2) =
      (a j : ℂ) * f ((j:ℝ)/2) - (if j=0 then f 0 else 0) := by
    by_cases hj : j=0 <;> simp [hj,sub_mul]
  simp_rw [h]
  rw [hs.tsum_sub (hasSum_ite_eq (0:ℤ) (f 0)).summable, tsum_ite_eq]

theorem pairCovariance_of_strict_factorial (Q : Measure (ℤ → ℕ)) [IsProbabilityMeasure Q]
    (hs : ∀ i : ℤ, MeasurePreserving (fun (N : ℤ → ℕ) j => N (i+j)) Q Q)
    (h₂ : ∀ i : ℤ, MemLp (fun N : ℤ → ℕ => (N i : ℝ)) 2 Q)
    (hmean : ∀ i : ℤ, (∫ N : ℤ → ℕ, (N i : ℝ) ∂Q) = 1/2)
    (hmatch : ∀ (f : SchwartzMap ℝ ℂ) (b : ℝ), b<1 →
      tsupport (fourierTransformCLM ℝ f) ⊆ Icc (-b) b →
      (∑' j : ℤ, (((2 * (∫ N : ℤ → ℕ, (N 0 : ℝ)*N j ∂Q) -
        (if j=0 then 1 else 0) : ℝ) : ℂ)) * f ((j:ℝ)/2)) =
        ∫ x, f x * (1-(sineKernel x : ℂ)^2)) :
    Windows.PairCovarianceFormula Q (2 * ∫ N, (falling2 (N 0):ℝ) ∂Q) := by
  let a := fun j => 2*(occupationCov Q j+1/4)
  let d := fun j => 2*(referenceCov j+1/4)
  have hL (i : ℤ) : MemLp (siteFluctuation i) 2 Q := (h₂ i).sub (memLp_const _)
  have ha (j : ℤ) : |a j| ≤ 2*(occupationCov Q 0+1/4) := by
    dsimp [a]
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := abs_add_le (occupationCov Q j) (1/4)
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/4)] at h
    linarith [abs_occupationCov_le_origin Q hs hL j]
  have hd (k : ℤ) : |d k| ≤ 2 := by
    have hsk : (halfSine k)^2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one _)
    dsimp [d,referenceCov]
    rw [abs_le]; split_ifs <;> constructor <;> nlinarith [sq_nonneg (halfSine k)]
  apply pairCovariance_of_strict_raw Q hs h₂
  intro f b hb hf
  have ht := hmatch f b hb hf
  have eq (j : ℤ) : 2*(∫ N : ℤ → ℕ, (N 0:ℝ)*N j ∂Q) = a j := by
    dsimp [a]; linarith [Model.uncentered_pair Q h₂ hmean j]
  simp_rw [eq] at ht
  rw [subtract_sample_zero a ha f] at ht
  have hstrict : tsupport (fourierTransformCLM ℝ f) ⊆ Ioo (-1) 1 := by
    intro x hx
    obtain ⟨hl,hr⟩ := hf hx
    exact ⟨by linarith, by linarith⟩
  have ref (j : ℤ) :
      ((d j - (if j=0 then 1 else 0) : ℝ) : ℂ) * f ((j:ℝ)/2) =
        (1/2:ℂ) * (f ((j:ℝ)/2) * (1-(halfSine j : ℂ)^2)) := by
    dsimp [d,referenceCov]
    by_cases hj : j=0 <;> simp [hj] <;> ring
  have hr := subtract_sample_zero d hd f
  simp_rw [ref] at hr
  rw [tsum_mul_left, half_grid_pair_reference f hstrict] at hr
  change (∑' j : ℤ, (a j : ℂ)*f ((j:ℝ)/2)) = ∑' j : ℤ, (d j : ℂ)*f ((j:ℝ)/2)
  linear_combination ht + hr

#print axioms pairCovariance_of_strict_factorial
end Work2
