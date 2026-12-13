module

public import Work2.W13PartialMatching
public import Work2.W13PhysicalPrime

@[expose] public section

/-! Smoothed uncentered moments over an arbitrary finite family of labeled
Schwartz tests. Finite label subsets use exactly the original bandwidths.
No bound on the sum of doubled widths is needed. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped FourierTransform Topology ContDiff
namespace Work2.Arithmetic

variable {A : Type*} [Fintype A]

theorem selected_prime_series_wick (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ)
    (hb : ∀ i, 0 ≤ b i) (ht : (∑ i,b i) < 2)
    (hs : ∀ i, tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i))
    {h : ℝ → ℂ} (hw : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (s : Finset A) :
    Tendsto (fun T : ℝ => (T:ℂ)⁻¹ * (∫ x : ℝ, h (x/T) *
      ∏ i ∈ s,primeSeries T (𝓕 (g i : ℝ → ℂ)) x))
      atTop (𝓝 (mixedWick (selectedFamily s (fun i => 𝓕 (g i : ℝ → ℂ))) * (∫ y : ℝ,h y))) := by
  have H := prime_series_schwartz_wick (selectedFamily s b) (selectedFamily s g)
    (fun i => hb _) (selected_strict s b hb ht) (fun i => hs _) hw hc
  apply H.congr
  intro T
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg (h (x/T) * ·)
    (prod_selectedFamily s (fun i => primeSeries T (𝓕 (g i : ℝ → ℂ)) x))

variable [DecidableEq A]

/-- Expand the deterministic contributions as singleton blocks and use
the full signed prime series on all remaining labels. -/
theorem prime_series_ordinary_wick (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ) (c : A → ℂ)
    (hb : ∀ i, 0 ≤ b i) (ht : (∑ i,b i) < 2)
    (hs : ∀ i, tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i))
    {h : ℝ → ℂ} (hw : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    Tendsto (fun T : ℝ => (T:ℂ)⁻¹ * (∫ x : ℝ, h (x/T) *
      ∏ i, (c i + primeSeries T (𝓕 (g i : ℝ → ℂ)) x)))
      atTop (𝓝 (partialMatchingSum c (fun i => 𝓕 (g i : ℝ → ℂ)) * (∫ y : ℝ,h y))) := by
  let p (T : ℝ) (i : A) := primeSeries T (𝓕 (g i : ℝ → ℂ))
  let m (T : ℝ) (s : Finset A) := (T:ℂ)⁻¹ * (∫ x : ℝ, h (x/T) * ∏ i ∈ s,p T i x)
  have H : Tendsto (fun T => addSingletons c (m T)) atTop
      (𝓝 (partialMatchingSum c (fun i => 𝓕 (g i : ℝ → ℂ)) * (∫ y : ℝ,h y))) := by
    unfold partialMatchingSum addSingletons
    rw [sum_mul]
    apply tendsto_finsetSum
    intro s _
    rw [mul_assoc]
    exact (selected_prime_series_wick b g hb ht hs hw hc s).const_mul _
  apply H.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  exact (smoothed_prod_add_singletons c (p T) (zero_lt_one.trans hT).ne'
    hw.continuous hc (fun i =>
      primeSeries_continuous_of_band hT _ ((subset_tsupport _).trans (hs i)))).symm

/-- Use the constant term of the actual translated explicit formula.
The limit is expressed by integrated connected frequency multipliers.
The physical zero statistic still needs its separate error transfer. -/
theorem prime_series_ordinary_frequency (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ)
    (hb : ∀ i, 0 ≤ b i) (ht : (∑ i,b i) < 2)
    (hs : ∀ i, tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i))
    {h : ℝ → ℂ} (hw : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    Tendsto (fun T : ℝ => (T:ℂ)⁻¹ * (∫ x : ℝ, h (x/T) *
      ∏ i, ((∫ y, g i y) + primeSeries T (𝓕 (g i : ℝ → ℂ)) x)))
      atTop (𝓝 (sineOrdinaryFrequencyMoment (fun i => ∫ y, g i y)
        (fun i => 𝓕 (g i : ℝ → ℂ)) * (∫ y : ℝ,h y))) := by
  rw [sine_ordinary_frequency_wick b _ _ hb ht (fun i => (subset_tsupport _).trans (hs i))]
  exact prime_series_ordinary_wick b g _ hb ht hs hw hc

#print axioms selected_prime_series_wick
#print axioms prime_series_ordinary_wick
#check prime_series_ordinary_frequency
#print axioms prime_series_ordinary_frequency

end Work2.Arithmetic
