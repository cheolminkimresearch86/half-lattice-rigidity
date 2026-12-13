module

public import Work2.W13SineTraceSingle
public import Work2.W13SineMomentAssembly
public import Work2.W13SingletonExpansion

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! All mixed ordinary sine moments for Schwartz factors in the strict
aggregate band. The left hand side expands the physical determinant on
every occurrence diagonal. The right hand side consists of singleton means
and centered frequency moments on the remaining labels. -/

noncomputable section
open MeasureTheory Finset Classical
open scoped FourierTransform
namespace Work2.Arithmetic
local instance instSetoidOrdinaryTrace (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _
local instance instQuotientOrdinaryTrace {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) :=
  Fintype.ofFinite _
variable {A : Type*} [Fintype A]

private theorem sine_single_total_add [Nonempty A] (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ)
    (ht : ∑ i, b i < 2)
    (hs : ∀ i, Function.support (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i)) :
    sineSingleTotal (fun i => (g i : ℝ → ℂ)) =
      sineCenteredBlock (fun i => 𝓕 (g i : ℝ → ℂ)) +
      (if Fintype.card A = 1 then (∏ i, ∫ y, g i y) else 0) := by
  rw [sine_single_total b g ht hs]
  by_cases hc : Fintype.card A = 1
  · have hw := sineStrict_of_widths b (fun i => 𝓕 (g i : ℝ → ℂ)) ht hs
    rw [ite_eq_left hc, ite_eq_left hc, sine_centered_not_pair _ hw (by omega), zero_add]
    simp [Real.fourier_real_eq_integral_exp_smul]
  · simp only [ite_eq_right hc, add_zero]

theorem sine_ordinary_moment [DecidableEq A] (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ)
    (hb : ∀ i, 0 ≤ b i) (ht : ∑ i,b i < 2)
    (hs : ∀ i, tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i)) :
    (∑ d : SineDiagram A, sineDiagramIntegral (fun i => (g i : ℝ → ℂ)) d) =
      sineOrdinaryFrequencyMoment (fun i => ∫ y,g i y) (fun i => 𝓕 (g i : ℝ → ℂ)) := by
  have hs' (i) := (subset_tsupport _).trans (hs i)
  rw [sine_diagram_integral_sum, ← sine_singleton_expansion _ _ b hb ht hs']
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.prod_congr rfl
  intro c _
  have : Nonempty (LabelBlock s c) := by
    obtain ⟨i,hi⟩ := Quotient.exists_rep c
    exact ⟨⟨i,hi⟩⟩
  exact sine_single_total_add (fun i : LabelBlock s c => b i.val) (fun i => g i.val)
    (fiber_width b hb ht s c) (fun i => hs' i.val)

theorem sine_ordinary_mixed_wick [DecidableEq A] (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ)
    (hb : ∀ i, 0 ≤ b i) (ht : ∑ i,b i < 2)
    (hs : ∀ i, tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i)) :
    (∑ d : SineDiagram A, sineDiagramIntegral (fun i => (g i : ℝ → ℂ)) d) =
      partialMatchingSum (fun i => ∫ y,g i y) (fun i => 𝓕 (g i : ℝ → ℂ)) :=
  (sine_ordinary_moment b g hb ht hs).trans
    (sine_ordinary_frequency_wick b _ _ hb ht (fun i => (subset_tsupport _).trans (hs i)))

#check sine_ordinary_moment
#check sine_ordinary_mixed_wick
#print axioms sine_ordinary_moment
#print axioms sine_ordinary_mixed_wick
end Work2.Arithmetic
