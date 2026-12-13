module

public import Work2.ConditionalPairing

@[expose] public section

/-! The conditional variance from the countable strict-band family of
self-averaged pair tests. The proof uses the two-point Gram identity
directly, so no conditional spectral representation is an input. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Work2.Windows

theorem sample_real_matching (n : ℕ) (w : ℤ → ℝ) (z : ℂ)
    (h : (∑' k : ℤ, cutoffTest n k*(w k:ℂ)) = z) :
    (∑' k : ℤ, sample n k*w k) = z.re := by
  have hf (k : ℤ) : (sample n k:ℂ) = cutoffTest n k := by
    apply Complex.ext
    · rfl
    · have hh := congrArg Complex.im (cutoffTest_real n (k:ℝ))
      change -(cutoffTest n (k:ℝ)).im = _ at hh
      change 0 = _
      linarith
  have he : (↑(∑' k : ℤ, sample n k*w k):ℂ) = z := by
    rw [Complex.ofReal_tsum]
    simp_rw [Complex.ofReal_mul,hf]
    exact h
  exact congrArg Complex.re he

theorem cutoff_sine_reference_limit :
    Tendsto (fun n => (∫ x, cutoffTest n x * (1 - (sineKernel x:ℂ)^2)).re)
      atTop (𝓝 (1/4:ℝ)) := by
  have hI (n : ℕ) : (∫ x, cutoffTest n x) = 1 := by
    have h := cutoff_inverse_pairing n 0
    have h0 := (spectralCutoff n).one_of_mem_closedBall
      (Metric.mem_closedBall_self (spectralCutoff n).rIn_pos.le)
    simpa [modulation,h0] using h
  have hS (n : ℕ) : Integrable (fun x => cutoffTest n x * (sineKernel x:ℂ)^2) := by
    apply (cutoffTest n).integrable.norm.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    apply ae_of_all
    intro x
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one _))
  simp_rw [mul_sub,mul_one, integral_sub (cutoffTest _).integrable (hS _),hI]
  have h := Complex.continuous_re.continuousAt.tendsto.comp (sine_square_cutoff_limit.const_sub 1)
  convert h using 2 <;> norm_num [Function.comp_def,Complex.div_re]

/-- Conditional factorial matching for the single sequence of unit-grid tests
suffices. All signed occupancies may be unbounded. -/
theorem conditional_variance_of_pair_tests (Q : Measure (ℤ → ℕ)) [IsProbabilityMeasure Q]
    (c : ℝ) (hs : ∀ i : ℤ, MeasurePreserving (siteShift i) Q Q)
    (h₂ : ∀ i : ℤ, MemLp (fun N : ℤ → ℕ => (N i:ℝ)) 2 Q)
    (hcov : PairCovarianceFormula Q c) (hp : Q (vacant 1) ≠ 0)
    (hmatch : ∀ n : ℕ,
      (∑' k : ℤ, sample n k * ((∫ N, (N 0:ℝ)*(N (2*k):ℝ) ∂cond Q (vacant 1)) - delta k))
        = (∫ x, cutoffTest n x * (1 - (sineKernel x:ℂ)^2)).re) :
    variance (occupationNat 0) (cond Q (vacant 1)) = 1/4 := by
  let ν := cond Q (vacant 1)
  let Y (k : ℤ) := siteFluctuation (2*k)
  let u := occupationNat 0
  let b (k : ℤ) := ∫ N, Y k N * u N ∂ν
  letI : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite hp (measure_ne_top _ _)
  have hu : MemLp u 2 ν := cond_memLp_of_memLp hp (h₂ 0)
  have hY (k : ℤ) : MemLp (Y k) 2 Q := (h₂ (2*k)).sub (memLp_const _)
  have hG (i j : ℤ) : (∫ N, Y i N*Y j N ∂Q) = (if i=j then (1/4:ℝ) else 0)+c/2 :=
    even_site_signed Q c hs hcov i j
  have hmean : (∫ N, u N ∂ν) = 1 := active_parity_mean Q c hs (fun i => h₂ i) hcov hp
  have hb (k : ℤ) : (∫ N, (N 0:ℝ)*(N (2*k):ℝ) ∂ν) = b k + 1/2 := by
    have hi : Integrable (fun N => Y k N * u N) ν := (cond_memLp_of_memLp hp (hY k)).integrable_mul hu
    have h (N : ℤ → ℕ) : (N 0:ℝ)*(N (2*k):ℝ) = Y k N*u N + u N/2 := by
      dsimp [Y,u,occupationNat,siteFluctuation]; ring
    simp_rw [h,integral_add hi ((hu.integrable one_le_two).div_const _),integral_div,hmean,b]
  have hpair (n : ℕ) :
      (∑' k : ℤ, sample n k * ((∫ N, (N 0:ℝ)*(N (2*k):ℝ) ∂ν)-delta k)) =
        (∑' k, sample n k*b k) + 1/2 - sample n 0 := by
    have hsm : Summable (fun k => sample n k*b k) := (conditional_weighted_bound hp hu hY hG _ (summable_sample n)).1
    have hd : Summable (fun k => sample n k*delta k) := summable_of_ne_finset_zero (s := {0}) (fun k hk => by simp [delta,show k≠0 by simpa using hk])
    simp_rw [hb,mul_sub,mul_add]
    rw [(hsm.add ((summable_sample n).mul_right _)).tsum_sub hd,hsm.tsum_add ((summable_sample n).mul_right _),
      tsum_mul_right,sample_total]
    have hD : (∑' k, sample n k*delta k) = sample n 0 := by
      rw [tsum_eq_single 0]
      · simp [delta]
      · intro k hk; simp [delta,hk]
    rw [hD,one_mul]
  have hlim := ((conditional_sample_pair_limit hp hu hY hG).add_const (1/2:ℝ)).sub sample_zero_limit
  have hstat (n : ℕ) : (∑' k, sample n k*b k)+1/2-sample n 0 =
      (∫ x, cutoffTest n x * (1 - (sineKernel x:ℂ)^2)).re := (hpair n).symm.trans (hmatch n)
  change Tendsto (fun n => (∑' k, sample n k*b k)+1/2-sample n 0) atTop (𝓝 (b 0+1/2-1)) at hlim
  simp_rw [hstat] at hlim
  have hv := tendsto_nhds_unique hlim cutoff_sine_reference_limit
  have h0 := hb 0
  change variance u ν = _
  rw [variance_eq_sub hu,hmean]
  simpa [u,occupationNat,sq] using (by
    simp only [mul_zero] at h0
    linarith : (∫ N, (N 0:ℝ)*(N 0:ℝ) ∂ν) - 1*1 = 1/4)

#print axioms cutoff_sine_reference_limit
#print axioms conditional_variance_of_pair_tests
end Work2.Windows
