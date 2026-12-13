module

public import Work2.MarkedAveraging

@[expose] public section

/-! Signed Schwartz anchors. The sample series, the expected series, and each
rearrangement are justified before using the strict Poisson identity. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace Work2.Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem anchored_pair_expectation_marks (hX : Measurable X) (hu : UnitIntensity P X)
    (hstat : Stationary P X) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (h₂ : LocalMoment P X 2)
    (w f : SchwartzMap ℝ ℂ) (F : SchwartzMap (Coordinates 2) ℂ)
    (hF : ∀ x, F x = w (x 0) * f (x 1 - x 0))
    (hw : tsupport (SchwartzMap.fourierTransformCLM ℝ w) ⊆ Ioo (-2) 2)
    (hw₀ : ∫ t, w t = 1) :
    (∫ ω, (X ω).factorialSum F ∂P) =
      ∑' j : ℤ, f ((j:ℝ)/2) * (2 * ((∫ ω, pairMark j (X ω).occupation ∂P : ℝ) : ℂ)) := by
  obtain ⟨B,hB⟩ := pairMark_moments hX hstat h₂
  apply expectation_marked hX hstat hl w hw hw₀ (fun j : ℤ => f ((j:ℝ)/2))
    (summable_half_samples f) pairMark measurable_pairMark (fun _ _ => Nat.cast_nonneg _) hB
  filter_upwards [hasSum_anchored_pair hX hu hl w f F hF] with ω h
  convert h using 1
  funext q
  by_cases hj : q.1 = 0 <;> simp [marked, shiftEncode, pairMark, distinctPairCount, hj, add_comm q.1 q.2]

theorem mark_to_second_moment (hX : Measurable X) (hu : UnitIntensity P X)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (h₂ : LocalMoment P X 2) (j : ℤ) :
    2 * (∫ ω, pairMark j (X ω).occupation ∂P) =
      2 * (∫ N : ℤ → ℕ, (N 0 : ℝ)*N j ∂occupationLaw P X) - (if j=0 then 1 else 0) := by
  have hN : Measurable (fun ω => (X ω).occupation) := Config.measurable_occupation.comp hX
  have mr (i : ℤ) : Measurable (fun N : ℤ → ℕ => (N i : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (measurable_pi_apply i)
  have er : (∫ N : ℤ → ℕ, (N 0 : ℝ)*N j ∂occupationLaw P X) =
      ∫ ω, ((X ω).occupation 0 : ℝ)*(X ω).occupation j ∂P :=
    integral_map hN.aemeasurable ((mr 0).mul (mr j)).aestronglyMeasurable
  rw [er]
  by_cases hj : j=0
  · subst j
    have ep := occupation_mean hu hl 0
    have h1 : Integrable (fun ω => ((X ω).occupation 0 : ℝ)) P :=
      Integrable.of_integral_ne_zero (by rw [ep]; norm_num)
    have hi : Integrable (fun ω => ((X ω).occupation 0 : ℝ)^2) P :=
      (occupationLaw_moment hX h₂ 0).comp_aemeasurable hN.aemeasurable
    have ha (N : ℤ → ℕ) : pairMark 0 N = (N 0 : ℝ)^2 - N 0 := by
      unfold pairMark distinctPairCount Work2.falling2
      cases h : N 0 <;> simp <;> ring
    simp only [ha, if_pos rfl, if_true, ← sq, integral_sub hi h1, ep]
    ring
  · simp [pairMark,distinctPairCount,hj]

/-- The complete process side of the strict relative pair correlation identity. -/
theorem anchored_pair_expectation (hX : Measurable X) (hu : UnitIntensity P X)
    (hstat : Stationary P X) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (h₂ : LocalMoment P X 2)
    (w f : SchwartzMap ℝ ℂ) (F : SchwartzMap (Coordinates 2) ℂ)
    (hF : ∀ x, F x = w (x 0) * f (x 1 - x 0))
    (hw : tsupport (SchwartzMap.fourierTransformCLM ℝ w) ⊆ Ioo (-2) 2)
    (hw₀ : ∫ t, w t = 1) :
    (∫ ω, (X ω).factorialSum F ∂P) =
      ∑' j : ℤ, (((2 * (∫ N : ℤ → ℕ, (N 0 : ℝ)*N j ∂occupationLaw P X) -
        (if j=0 then 1 else 0) : ℝ) : ℂ)) * f ((j:ℝ)/2) := by
  rw [anchored_pair_expectation_marks hX hu hstat hl h₂ w f F hF hw hw₀]
  apply tsum_congr
  intro j
  rw [← mark_to_second_moment hX hu hl h₂ j, Complex.ofReal_mul]
  push_cast
  ring

#print axioms anchored_pair_expectation_marks
#print axioms mark_to_second_moment
#print axioms anchored_pair_expectation
end Work2.Model
