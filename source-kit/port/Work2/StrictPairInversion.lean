module

public import Work2.CardinalSynthesis
public import Work2.PairInversion

@[expose] public section

/-! Bridge from unrestricted strict-band lattice tests to the complete covariance
recurrence in Section 2. The Fourier cutoffs and their widths are chosen here. -/

noncomputable section
open MeasureTheory Set Filter SchwartzMap
open scoped Topology
namespace Work2

private def eps (n : ℕ) : ℝ := (1/((n:ℝ)+1))/4
private def dilation (n : ℕ) : ℝ := 1-2*eps n
private lemma heps (n : ℕ) : 0 < eps n := by dsimp [eps]; positivity
private lemma heps_le (n : ℕ) : eps n ≤ 1/4 := by
  have hn : 1/((n:ℝ)+1) ≤ 1 := (div_le_one₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  dsimp [eps]; linarith
private lemma heps_lim : Tendsto eps atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (1/((n:ℝ)+1))/4) atTop (𝓝 0)
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (4:ℝ)
private lemma hr_lim : Tendsto dilation atTop (𝓝 1) := by
  simpa [dilation] using! (tendsto_const_nhds (x := (1:ℝ))).sub (heps_lim.const_mul 2)

/-- Every compactly bandlimited Schwartz test with strict margin suffices. -/
theorem pairCovariance_of_strict_raw (Q : Measure (ℤ → ℕ)) [IsProbabilityMeasure Q]
    (hs : ∀ i : ℤ, MeasurePreserving (fun (N : ℤ → ℕ) j => N (i+j)) Q Q)
    (h₂ : ∀ i : ℤ, MemLp (fun N : ℤ → ℕ => (N i : ℝ)) 2 Q)
    (hmatch : ∀ (f : SchwartzMap ℝ ℂ) (b : ℝ), b<1 →
      tsupport (fourierTransformCLM ℝ f) ⊆ Icc (-b) b →
      (∑' k : ℤ, ((2*(occupationCov Q k+1/4):ℝ):ℂ) * f ((k:ℝ)/2)) =
        ∑' k : ℤ, ((2*(referenceCov k+1/4):ℝ):ℂ) * f ((k:ℝ)/2)) :
    Windows.PairCovarianceFormula Q (2 * ∫ N, (falling2 (N 0):ℝ) ∂Q) := by
  let χ := fun x : ℝ => (bandCutoff x).re
  have hc : Continuous χ := Complex.continuous_re.comp bandCutoff.continuous
  have hχ : χ 0 = 1 := by simp [χ]
  have hB (x : ℝ) : |χ x| ≤ 1 := (Complex.abs_re_le_norm _).trans (bandCutoff_norm_le_one x)
  have hr (n : ℕ) : 1/2 ≤ dilation n := by dsimp [dilation]; linarith [heps_le n]
  apply pairCovariance_of_cardinal_matching Q hs h₂ hr_lim hr heps_lim hc hχ hB
  intro j n
  let f := cardinalTest j (dilation n) (eps n) (heps n)
  have h := hmatch f (dilation n + eps n) (by dsimp [dilation]; linarith [heps n])
    (cardinalTest_band _ _ _ (by linarith [hr n]) _)
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_tsum, Complex.ofReal_mul]
  have he (x : ℝ) : ((cutoffCardinal j (dilation n) (eps n) χ x : ℝ):ℂ) = f x := by
    change ((adjacentCardinal j (dilation n*x) * χ (eps n*x):ℝ):ℂ) = cardinalTest j (dilation n) (eps n) (heps n) x
    rw [Complex.ofReal_mul, cardinalTest_apply]
    rw [show (χ (eps n*x):ℂ) = bandCutoff (eps n*x) from
      Complex.conj_eq_iff_re.mp (bandCutoff_real _)]
  simp_rw [he]
  simpa only [Complex.ofReal_mul] using h

#print axioms pairCovariance_of_strict_raw
end Work2
