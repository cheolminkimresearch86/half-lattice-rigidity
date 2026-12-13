module

public import Work2.CardinalLimit
public import Work2.ErgodicConclusion
public import Work2.Spectrum

@[expose] public section

/-! The adjacent cardinal-test equality implies precisely the covariance hypothesis
used by the terminal theorem, with collision coefficient computed from the law. -/

open MeasureTheory Filter
open scoped Topology
namespace Work2

theorem abs_occupationCov_le_origin (Q : Measure (ℤ → ℕ))
    (hs : ∀ i : ℤ, MeasurePreserving (fun (N : ℤ → ℕ) j => N (i+j)) Q Q)
    (h₂ : ∀ i, MemLp (siteFluctuation i) 2 Q) (j : ℤ) :
    |occupationCov Q j| ≤ occupationCov Q 0 := by
  have diag (i : ℤ) : (∫ N, (siteFluctuation i N)^2 ∂Q) = occupationCov Q 0 := by
    simpa [sq] using (occupationCov_lag Q hs i i).symm
  have hi : Integrable (fun N => siteFluctuation 0 N * siteFluctuation j N) Q :=
    (h₂ 0).integrable_mul (h₂ j)
  have hm := ((h₂ 0).integrable_sq.add (h₂ j).integrable_sq).div_const 2
  have h (N : ℤ → ℕ) : |siteFluctuation 0 N * siteFluctuation j N| ≤
      ((siteFluctuation 0 N)^2 + (siteFluctuation j N)^2)/2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (siteFluctuation 0 N - siteFluctuation j N),
      sq_nonneg (siteFluctuation 0 N + siteFluctuation j N)]
  calc
    _ ≤ ∫ N, |siteFluctuation 0 N * siteFluctuation j N| ∂Q := abs_integral_le_integral_abs
    _ ≤ ∫ N, ((siteFluctuation 0 N)^2 + (siteFluctuation j N)^2)/2 ∂Q := integral_mono hi.abs hm h
    _ = _ := by rw [integral_div, integral_add (h₂ 0).integrable_sq (h₂ j).integrable_sq, diag, diag]; ring

/-- The normalized weights are explicitly the raw (diagonal-including) coefficients,
for the process and the reference. The hypothesis is equality on smooth regularized
cardinals. No spectral measure, free alternating constant, or `c` is taken as input. -/
theorem pairCovariance_of_cardinal_matching (Q : Measure (ℤ → ℕ)) [IsProbabilityMeasure Q]
    (hs : ∀ i : ℤ, MeasurePreserving (fun (N : ℤ → ℕ) j => N (i+j)) Q Q)
    (h₂ : ∀ i : ℤ, MemLp (fun N : ℤ → ℕ => (N i : ℝ)) 2 Q)
    {r ε : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1)) (hr' : ∀ n, 1/2 ≤ r n)
    (he : Tendsto ε atTop (𝓝 0)) {χ : ℝ → ℝ} (hc : Continuous χ) (hχ : χ 0 = 1)
    {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    (hmatch : ∀ j n, (∑' k : ℤ, 2*(occupationCov Q k+1/4) * cutoffCardinal j (r n) (ε n) χ ((k:ℝ)/2)) =
      ∑' k : ℤ, 2*(referenceCov k+1/4) * cutoffCardinal j (r n) (ε n) χ ((k:ℝ)/2)) :
    Windows.PairCovarianceFormula Q (2 * ∫ N, (falling2 (N 0):ℝ) ∂Q) := by
  have hL (i : ℤ) : MemLp (siteFluctuation i) 2 Q := (h₂ i).sub (memLp_const _)
  have hab (k : ℤ) : |2*(occupationCov Q k+1/4)| ≤ 2*(occupationCov Q 0+1/4) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
    calc _ ≤ |occupationCov Q k|+|(1/4:ℝ)| := abs_add_le _ _
         _ ≤ _ := by
           rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
           linarith [abs_occupationCov_le_origin Q hs hL k]
  have hbr (k : ℤ) : |2*(referenceCov k+1/4)| ≤ 2 := by
    have hsk : (halfSine k)^2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one _)
    rw [referenceCov, abs_le]; split_ifs <;> constructor <;> nlinarith [sq_nonneg (halfSine k)]
  have hzero : referenceCov 0 = 1/4 := by norm_num [referenceCov]
  intro i j
  have heq := pair_recursion_of_cutoffs _ _ hr hr' he hc hχ hB hab hbr hmatch ((j:ℤ)-i)
  rw [hzero, occupationCov_zero Q (h₂ 0)] at heq
  change (∫ N, siteFluctuation (i:ℤ) N * siteFluctuation (j:ℤ) N ∂Q) = _
  rw [← occupationCov_lag Q hs]
  have hsign : (-1:ℝ)^((j:ℤ)-(i:ℤ)) = (-1:ℝ)^i * (-1:ℝ)^j := by
    rw [zpow_sub₀ (by norm_num : (-1:ℝ) ≠ 0), zpow_natCast, zpow_natCast,
      div_eq_mul_inv, ← inv_pow, inv_neg, inv_one, mul_comm]
  rw [hsign, referenceCov] at heq
  have hidx : ((j:ℤ)-(i:ℤ)=0) ↔ i=j := by omega
  simp only [hidx] at heq
  linarith

#print axioms abs_occupationCov_le_origin
#print axioms pairCovariance_of_cardinal_matching
end Work2
