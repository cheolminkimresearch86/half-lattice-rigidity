module

public import Work2.Cardinal
public import Work2.SineFourier

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! A uniform, integrable decay estimate for the dilated adjacent cardinal
functions, required when passing to the boundary of the strict pair band. -/
namespace Work2

theorem adjacentCardinal_weighted_tail (j : ℤ) (x : ℝ) :
    |adjacentCardinal j x| * |2*x-j| * |2*x-j-1| ≤ 1 := by
  by_cases ha : 2*x-j = 0
  · simp [ha]
  by_cases hb : 2*x-j-1 = 0
  · simp [hb]
  rw [adjacentCardinal_cancel _ _ ha hb, abs_div, abs_neg, abs_mul, abs_mul,
    abs_of_pos Real.pi_pos]
  have he : |Real.sin (Real.pi*(2*x-j))| / (Real.pi * |2*x-j| * |2*x-j-1|) *
      |2*x-j| * |2*x-j-1| = |Real.sin (Real.pi*(2*x-j))| / Real.pi := by
    field_simp [Real.pi_ne_zero, abs_ne_zero.mpr ha, abs_ne_zero.mpr hb] <;> ring
  rw [he, div_le_iff₀ Real.pi_pos, one_mul]
  exact (Real.abs_sin_le_one _).trans (by linarith [Real.one_le_pi_div_two])

theorem adjacentCardinal_dilated_bound (j : ℤ) (x r : ℝ) (hr : 1/2 ≤ r) :
    |adjacentCardinal j (r*x)| * (1+|x|)^2 ≤ 2*(5+2*|(j:ℝ)|)^2 + 16 := by
  have hbase : |adjacentCardinal j (r*x)| ≤ 2 := by
    unfold adjacentCardinal
    have h₁ := abs_sineKernel_le_one (2*(r*x)-j)
    have h₂ := abs_sineKernel_le_one (2*(r*x)-j-1)
    exact (abs_add_le _ _).trans (by linarith)
  by_cases hx : |x| ≤ 2*(|(j:ℝ)|+2)
  · have hf : 1+|x| ≤ 5+2*|(j:ℝ)| := by linarith
    have h := mul_le_mul hbase (pow_le_pow_left₀ (by positivity) hf 2) (sq_nonneg _) (by norm_num)
    linarith
  let a : ℝ := 2*(r*x)-j
  let b : ℝ := 2*(r*x)-j-1
  have hbnd : |x| ≤ |2*(r*x)| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ r)]
    norm_num
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2*r-1) (abs_nonneg x)]
  have hA : |2*(r*x)| ≤ |a|+|(j:ℝ)| := by simpa [a] using abs_add_le a (j:ℝ)
  have hB : |a| ≤ |b|+1 := by simpa [a, b] using abs_add_le b 1
  have hA' : 1+|x| ≤ 4*|a| := by linarith [abs_nonneg (j:ℝ)]
  have hB' : 1+|x| ≤ 4*|b| := by linarith [abs_nonneg (j:ℝ)]
  have hs : (1+|x|)^2 ≤ 16 * |a| * |b| := by
    rw [sq]
    calc
      _ ≤ (4*|a|)*(4*|b|) := mul_le_mul hA' hB' (by positivity) (by positivity)
      _ = _ := by ring
  have hz := mul_le_mul_of_nonneg_left hs (abs_nonneg (adjacentCardinal j (r*x)))
  have ht : |adjacentCardinal j (r*x)| * |a| * |b| ≤ 1 := adjacentCardinal_weighted_tail j _
  nlinarith [sq_nonneg (5+2*|(j:ℝ)|)]

#print axioms adjacentCardinal_weighted_tail
#print axioms adjacentCardinal_dilated_bound
end Work2
