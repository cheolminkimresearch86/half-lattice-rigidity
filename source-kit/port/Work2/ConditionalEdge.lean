module

public import Work2.ErgodicConclusion

@[expose] public section

/-!
# The conditional Nyquist mode on the even sublattice

The full pair formula implies a diagonal plus constant covariance on even
sites. Alternating the signs moves that constant to the boundary, where
even windows cancel it exactly. Hence the alternating average has vanishing
mean square even after restriction to any positive-probability event.
-/

open Filter MeasureTheory
open scoped BigOperators Topology
namespace Work2.Windows

/-- The uncentered sign is harmless on an even window. -/
noncomputable def modulatedEven (i : ℕ) (N : ℤ → ℕ) : ℝ :=
  (-1:ℝ)^i * centeredOccupation (2*i) N

private theorem sign_square (i : ℕ) : (-1:ℝ)^i * (-1)^i = 1 := by
  rw [← mul_pow]; norm_num

theorem even_site_covariance (Q : Measure (ℤ → ℕ)) (c : ℝ)
    (hcov : PairCovarianceFormula Q c) (i j : ℕ) :
    (∫ N, centeredOccupation (2*i) N * centeredOccupation (2*j) N ∂Q) =
      (if i=j then (1/4:ℝ) else 0) + c/2 := by
  rw [hcov]
  simp only [pow_mul, even_two.neg_one_pow, one_pow, mul_one,
    Nat.mul_right_inj (by decide : (2:ℕ) ≠ 0)]
  by_cases h : i=j
  · subst j
    simp
    ring
  · have hk : ((2*j:ℕ):ℤ) - ((2*i:ℕ):ℤ) ≠ 0 := by omega
    have he : (((2*j:ℕ):ℤ) - ((2*i:ℕ):ℤ)) % 2 = 0 := by omega
    rw [halfSine_even_zero _ hk he]
    simp [h]

private theorem modulatedEven_mul (i j : ℕ) (N : ℤ → ℕ) :
    modulatedEven i N * modulatedEven j N =
      ((-1:ℝ)^i * (-1)^j) * (centeredOccupation (2*i) N * centeredOccupation (2*j) N) := by
  unfold modulatedEven
  ring

theorem modulated_even_covariance (Q : Measure (ℤ → ℕ)) (c : ℝ)
    (hcov : PairCovarianceFormula Q c) (i j : ℕ) :
    (∫ N, modulatedEven i N * modulatedEven j N ∂Q) =
      (if i=j then (1/2:ℝ) else 0) - (if i=j then (1:ℝ) else 0)^2/4 +
        (c/2) * (-1)^i * (-1)^j := by
  simp_rw [modulatedEven_mul]
  rw [integral_const_mul, even_site_covariance Q c hcov]
  by_cases h : i=j
  · subst j
    simp only [if_true, sign_square, one_mul]
    rw [mul_assoc, sign_square]
    ring
  · simp [h]
    ring

theorem conditional_even_modulation_tendsto (Q : Measure (ℤ → ℕ)) (c : ℝ)
    (hij : ∀ i j, Integrable (fun N => centeredOccupation i N * centeredOccupation j N) Q)
    (hcov : PairCovarianceFormula Q c) (E : Set (ℤ → ℕ)) :
    Tendsto (fun m => ∫ N, (centeredWindow modulatedEven m N)^2 ∂(ProbabilityTheory.cond Q E))
      atTop (𝓝 0) := by
  have hY (i j : ℕ) : Integrable (fun N => modulatedEven i N * modulatedEven j N) Q := by
    simp_rw [modulatedEven_mul]
    exact (hij _ _).const_mul _
  have hfull := centeredWindow_mean_square_tendsto modulatedEven
    (fun i j => if i=j then 1 else 0) (c/2) hY (modulated_even_covariance Q c hcov)
  let C := (Q E)⁻¹.toReal
  have hc : 0 ≤ C := ENNReal.toReal_nonneg
  have hlim := hfull.const_mul C
  rw [mul_zero] at hlim
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) _ hlim
  intro m
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ fun N => sq_nonneg _) (centeredWindow_sq_integrable _ hY m)) hc

#print axioms modulated_even_covariance
#print axioms conditional_even_modulation_tendsto

end Work2.Windows
