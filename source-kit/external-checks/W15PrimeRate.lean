module

public import W15PrimeAssembly
public import W15DiagRate

@[expose] public section

/-! Quantitative ordinary prime statistics from all signed prime powers.
The arithmetic diagonal bound and off-diagonal estimate are internal. -/
open Finset MeasureTheory
open scoped FourierTransform ContDiff
namespace Work2.Arithmetic

theorem prime_ordinary_rate
    {A : Type*} [Fintype A] [DecidableEq A] (hn : Fintype.card A ≤ 4)
    {T : ℝ} (ht : 1<T) (hl : 1≤Real.log T) (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ)
    {C C₁ D H : ℚ} (hC : 1≤C) (h1 : 1≤C₁) (hD : D<2) (hband : (∑ i,b i)≤(D:ℝ))
    (hb : ∀i, 0≤b i) (hs : ∀i, tsupport (𝓕 (g i : ℝ→ℂ)) ⊆ Set.Icc (-b i) (b i))
    (hG : ∀i x, ‖𝓕 (g i : ℝ→ℂ) x‖ ≤ (C:ℝ))
    (hG' : ∀i x, ‖deriv (𝓕 (g i : ℝ→ℂ)) x‖ ≤ (C₁:ℝ))
    {w : ℝ→ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hw1 : ‖∫ x : ℝ, w x‖ ≤ 1)
    (hH : (∫ x : ℝ, ‖iteratedDeriv (integrationDepth D) w x‖) ≤ (H:ℝ)) :
    ‖(T:ℂ)⁻¹ * (∫ x : ℝ, w (x/T) * ∏ i, physicalPrimeApprox (g i) T x)
      - sineOrdinaryFrequencyMoment (fun i => ∫ y,g i y) (fun i => 𝓕 (g i : ℝ→ℂ)) *
        (∫ y : ℝ,w y)‖ ≤ (primeOrdinaryQ C C₁:ℝ)/Real.log T + (primeOffQ C D H:ℝ)/T :=
  prime_ordinary_rate_of_diagonal (@prime_diagonal_rate) hn ht hl b g hC h1 hD hband hb hs
    hG hG' hw hc hw1 hH

#check prime_ordinary_rate
#print axioms prime_ordinary_rate
end Work2.Arithmetic
