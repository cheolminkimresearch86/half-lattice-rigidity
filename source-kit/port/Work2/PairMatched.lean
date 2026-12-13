module

public import Work2.PairTest
public import Work2.AnchorBump
public import Work2.PairReference

@[expose] public section

/-! Equality of the original two-occurrence tests and the reference lattice
sum, after selecting the anchor strictly inside the two-dimensional band. -/
noncomputable section
open MeasureTheory Set SchwartzMap
namespace Work2.Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem matched_anchored_pair (hm : Matches P X 2) (f : SchwartzMap ℝ ℂ)
    {b : ℝ} (hb : b<1) (hf : tsupport (fourierTransformCLM ℝ f) ⊆ Icc (-b) b) :
    ∃ w : SchwartzMap ℝ ℂ, (∫ x, w x) = 1 ∧
      tsupport (fourierTransformCLM ℝ w) ⊆ Ioo (-2:ℝ) 2 ∧
      StrictTest (anchoredPair w f) ∧
      (∫ ω, (X ω).factorialSum (anchoredPair w f) ∂P) =
        (∑' k : ℤ, f ((k:ℝ)/2) * (1 - (Work2.halfSine k : ℂ)^2))/2 := by
  let d := min 1 (1-b)
  have hd : 0<d := lt_min (by norm_num) (by linarith)
  let w := Work2.narrowAnchor d hd
  have hwidth : d+2*b<2 := by dsimp [d]; linarith [min_le_right (1:ℝ) (1-b)]
  have hsmall : tsupport (fourierTransformCLM ℝ w) ⊆ Ioo (-2:ℝ) 2 := by
    intro ξ hξ
    obtain ⟨hl,hr⟩ := Work2.narrowAnchor_support d hd hξ
    have h₁ : d ≤ 1 := min_le_left _ _
    constructor <;> linarith
  have ha := strict_anchoredPair w f (Work2.narrowAnchor_support d hd) hf hwidth
  refine ⟨w,Work2.narrowAnchor_integral d hd,hsmall,ha,?_⟩
  rw [hm _ ha, reference_anchoredPair, Work2.narrowAnchor_integral, one_mul]
  have hf' : tsupport (fourierTransformCLM ℝ f) ⊆ Ioo (-1:ℝ) 1 := by
    intro ξ hξ
    obtain ⟨h₁,h₂⟩ := hf hξ
    constructor <;> linarith
  have H := Work2.half_grid_pair_reference f hf'
  push_cast
  linear_combination -H/2

end Work2.Model
