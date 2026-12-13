module
public import Work2.W13SineWick
@[expose] public section
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped FourierTransform Topology ContDiff
namespace Work2.Arithmetic
local instance instSetoidFreqMom (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _
local instance instQuotientFreqMom {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _
variable {n : ℕ}

/-- The centered moment expressed as a sum over partitions, each block
carrying its own integrated single-cycle frequency multiplier. -/
def sineFrequencyMoment (G : Fin n → ℝ → ℂ) : ℂ :=
  ∑ s : Setoid (Fin n), ∏ c : Quotient s, sineCenteredBlock (fun i : LabelBlock s c => G i.val)

theorem sine_strict_block (b : Fin n → ℝ) (G : Fin n → ℝ → ℂ)
    (hb : ∀ i, 0 ≤ b i) (ht : ∑ i,b i < 2)
    (hs : ∀ i, Function.support (G i) ⊆ Set.Icc (-b i) (b i))
    (s : Setoid (Fin n)) (c : Quotient s) :
    sineStrict (fun i : LabelBlock s c => G i.val) := by
  refine sineStrict_of_widths (fun i => b i.val) _ ?_ (fun i => hs i.val)
  have he : (∑ i : LabelBlock s c, b i.val) = ∑ j ∈ univ.image (fun i : LabelBlock s c => i.val), b j :=
    (sum_image (f:=b) (g:=fun i : LabelBlock s c => i.val) (fun _ _ _ _ he => Subtype.ext he)).symm
  rw [he]
  exact lt_of_le_of_lt (sum_le_univ_sum_of_nonneg hb) ht

theorem sine_frequency_wick (b : Fin n → ℝ) (G : Fin n → ℝ → ℂ)
    (hb : ∀ i, 0 ≤ b i) (ht : ∑ i,b i < 2)
    (hs : ∀ i, Function.support (G i) ⊆ Set.Icc (-b i) (b i)) :
    sineFrequencyMoment G = mixedWick G := by
  unfold sineFrequencyMoment mixedWick
  apply sum_congr rfl
  intro s _
  by_cases h : IsPairPartition s
  · rw [dif_pos h]
    apply prod_congr rfl
    intro c _
    exact sine_centered_pair _ (sine_strict_block b G hb ht hs s c) (h c)
  · rw [dif_neg h]
    unfold IsPairPartition at h
    push Not at h
    obtain ⟨c,hc⟩ := h
    exact prod_eq_zero (mem_univ c) (sine_centered_not_pair _ (sine_strict_block b G hb ht hs s c) hc)

/-- Both sides now use the actual kernel integrals and the actual Mangoldt
series. This is the centered, smoothly height-weighted frequency statement. -/
theorem prime_series_sine_frequency (b : Fin n→ℝ) (g : Fin n→SchwartzMap ℝ ℂ)
    (hb : ∀i,0≤b i) (ht : (∑ i,b i)<2)
    (hs : ∀i,tsupport (𝓕 ((g i):ℝ→ℂ))⊆Set.Icc (-b i) (b i))
    {h : ℝ→ℂ} (hw : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    Tendsto (fun T : ℝ => (T:ℂ)⁻¹*(∫ s : ℝ,h (s/T)*∏ i,primeSeries T (𝓕 ((g i):ℝ→ℂ)) s))
      atTop (𝓝 (sineFrequencyMoment (fun i => 𝓕 ((g i):ℝ→ℂ))*(∫ x : ℝ,h x))) := by
  rw [sine_frequency_wick b _ hb ht (fun i => (subset_tsupport _).trans (hs i))]
  exact prime_series_schwartz_wick b g hb ht hs hw hc

#print axioms sine_frequency_wick
#print axioms prime_series_sine_frequency
end Work2.Arithmetic
