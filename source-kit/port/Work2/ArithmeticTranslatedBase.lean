module

public import Work2.ArithmeticPhysicalBase
public import Work2.W9PrimeOffDiagonal
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform Topology
namespace Work2.Arithmetic

def physicalZeroStatistic (h : normalizedCounting) (g : SchwartzMap ℝ ℂ) (s T : ℝ) : ℂ :=
  ∑' p : FullSigned, g ((Real.log T/(2*Real.pi))*(fullSignedHeight h p-s))

def LocalExplicitBound (h : normalizedCounting) (g : SchwartzMap ℝ ℂ)
    (a b : ℝ) (prime : ℝ → ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ T : ℝ, Real.exp 7 ≤ T → ∀ s ∈ Icc (a*T) (b*T),
    Summable (fun p : FullSigned => g ((Real.log T/(2*Real.pi))*(fullSignedHeight h p-s))) ∧
    ‖physicalZeroStatistic h g s T-(∫ x, g x)-prime T s‖ ≤ C/Real.log T

def TranslatedExplicitFormula (h : normalizedCounting) : Prop :=
  ∀ (g : SchwartzMap ℝ ℂ) (r a b : ℝ), 0≤r → 0<a → a<b →
    tsupport (𝓕 (g:ℝ→ℂ)) ⊆ Icc (-r) r →
    LocalExplicitBound h g a b (fun T => primeSeries T (𝓕 (g:ℝ→ℂ)))

end Work2.Arithmetic
