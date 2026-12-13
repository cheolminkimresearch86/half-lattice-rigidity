module

public import Work2.W13PrimeMoment
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section

/-! Appendix B.1's pure-prime mixed moments with the original complex
Schwartz tests. Real bandwidths need only have sum less than two. -/
noncomputable section
open MeasureTheory Filter Set
open scoped FourierTransform Topology ContDiff
namespace Work2.Arithmetic

theorem mixedPairCovariance_symm (F G : ℝ→ℂ) : mixedPairCovariance F G=mixedPairCovariance G F := by
  unfold mixedPairCovariance
  rw [←integral_neg_eq_self (fun u : ℝ => ((|u|:ℝ):ℂ)*(G u*F (-u)))]
  simp only [abs_neg,neg_neg,mul_comm (G _) (F _)]

theorem prime_series_schwartz_wick {n : ℕ} (b : Fin n→ℝ) (g : Fin n→SchwartzMap ℝ ℂ)
    (hb : ∀i,0≤b i) (hstrict : (∑ i,b i)<2)
    (hs : ∀i,tsupport (𝓕 ((g i):ℝ→ℂ))⊆Icc (-b i) (b i))
    {h : ℝ→ℂ} (hw : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    Tendsto (fun T : ℝ => (T:ℂ)⁻¹*(∫ s : ℝ,h (s/T)*∏ i,primeSeries T (𝓕 ((g i):ℝ→ℂ)) s))
      atTop (𝓝 (mixedWick (fun i => 𝓕 ((g i):ℝ→ℂ))*(∫ x : ℝ,h x))) := by
  obtain ⟨D,hD₀,hD₁⟩ := exists_rat_btwn hstrict
  let G (i : Fin n) : SchwartzMap ℝ ℂ := 𝓕 (g i)
  exact prime_series_mixed_limit b (fun i => SchwartzMap.seminorm ℝ 0 0 (G i))
    (fun i => (G i:ℝ→ℂ)) hb (fun i x => (G i).norm_le_seminorm ℝ x) (fun i => (G i).smooth 1)
    (fun i => (subset_tsupport _).trans (hs i)) hw hc (show D<2 by exact_mod_cast hD₁) hD₀.le

#print axioms mixedPairCovariance_symm
#print axioms prime_series_schwartz_wick
end Work2.Arithmetic
