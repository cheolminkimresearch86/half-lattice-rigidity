module

public import Work2.SelfAveraging
public import Work2.GeneralOccurrence

@[expose] public section

/-! Lemma 2 in its original lattice-free scope. -/
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform Topology
namespace Work2
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Model.Config}

theorem pair_self_averaging (hX : Measurable X) (hs : Model.Stationary P X)
    (hu : Model.UnitIntensity P X) (hm : Model.LocalMoment P X 4)
    (h2 : Model.Matches P X 2) (h3 : Model.Matches P X 3) (h4 : Model.Matches P X 4)
    (w f : SchwartzMap ℝ ℂ) {b B : ℝ} (hb : b < 1/2)
    (hwband : tsupport (𝓕 (w : ℝ → ℂ)) ⊆ Icc (-B) B) (hfband : tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Icc (-b) b)
    (hw : ∀ x, star (w x) = w x) (hf : ∀ x, star (f x) = f x) (hw₁ : (∫ x, w x) = 1) :
    (∀ᶠ L : ℝ in atTop, (fun ω => spatialPairLp P X w f L ω) =ᵐ[P]
      fun ω => (spatialPair w f L (X ω)).re) ∧
    Tendsto (spatialPairLp P X w f) atTop (𝓝 (Lp.const 2 P (pairReferenceValue f))) :=
  self_averaging_of_moments h2 w f hb hwband hfband hw hf hw₁ fun L hL hband =>
    pair_second_moment_of_integrable hX hu (fun _ hn h₄ F =>
      Model.integrable_factorial_general hX hs hu hn (hm.lower hX h₄) F) h2 h3 h4 w f L b B hL hwband hfband hband

#print axioms pair_self_averaging
end Work2
