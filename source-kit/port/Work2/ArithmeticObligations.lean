module

public import Work2.W9SignedTest
public import Work2.W9Unfolding
public import Work2.ArithmeticTranslatedBase

@[expose] public section

/-! Exact interfaces for the missing analytic-number-theory proofs. The
propositions here are definitions. No proof of either arithmetic input
is declared. The checked equivalence makes the finite implementation of
the prime sum available without altering the explicit-formula obligation. -/
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform Topology
namespace Work2.Arithmetic
open Model
theorem localExplicitBound_finite_iff (h : normalizedCounting) (g : SchwartzMap ℝ ℂ)
    (r a b : ℝ) (hS : tsupport (𝓕 (g:ℝ→ℂ)) ⊆ Icc (-r) r) :
    LocalExplicitBound h g a b (fun T => primePolynomial T r (𝓕 (g:ℝ→ℂ))) ↔
    LocalExplicitBound h g a b (fun T => primeSeries T (𝓕 (g:ℝ→ℂ))) := by
  have hs : Function.support (𝓕 (g:ℝ→ℂ)) ⊆ Icc (-r) r := (subset_tsupport _).trans hS
  have hT {T : ℝ} (he : Real.exp 7≤T) : 1<T := (by linarith [Real.add_one_le_exp (7:ℝ)] : (1:ℝ)<Real.exp 7).trans_le he
  constructor <;> rintro ⟨C,hC,H⟩ <;> refine ⟨C,hC,fun T ht s hh => ?_⟩
  · simpa only [primePolynomial_eq_series (hT ht) _ hs] using H T ht s hh
  · simpa only [primePolynomial_eq_series (hT ht) _ hs] using H T ht s hh

def SignedAllOrders (h : normalizedCounting) : Prop :=
  ∀ {n : ℕ}, 2≤n → ∀ F : SchwartzMap (Coordinates n) ℂ, StrictTest F →
    Tendsto (signedTest h F) atTop (𝓝 (sineTest F))

theorem signed_through_four_of_all {h : normalizedCounting} (ha : SignedAllOrders h) :
    SignedStrictTwoThroughFour h := fun hn _ F hf => ha hn F hf
end Work2.Arithmetic
