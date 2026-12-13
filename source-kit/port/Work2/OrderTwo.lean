module

public import Work2.MainReduction
public import Work2.PairMatched
public import Work2.PairExpectation
public import Work2.ReducedPairInversion

@[expose] public section

/-! Equation (11) from precisely the second-order input of the physical process.
The proof uses adjacent cardinal tests to determine the undetected alternating
atom in physical space. No Herglotz theorem is postulated. -/
open MeasureTheory Set SchwartzMap
open Work2.Windows
namespace Work2.Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Config}

theorem pair_covariance_from_matches (hX : Measurable X) (hs : Stationary P X)
    (hu : UnitIntensity P X) (hm : LocalMoment P X 2)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (hmatch : Matches P X 2) :
    PairCovarianceFormula (occupationLaw P X) (collision (occupationLaw P X)) := by
  let Q := occupationLaw P X
  letI : IsProbabilityMeasure Q := occupationLaw_probability hX
  have hL (j : ℤ) : MemLp (fun N : ℤ → ℕ => (N j : ℝ)) 2 Q := by
    have hf : Measurable (fun N : ℤ → ℕ => (N j : ℝ)) :=
      (measurable_of_countable fun n : ℕ => (n:ℝ)).comp (measurable_pi_apply j)
    exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 (occupationLaw_moment hX hm j)
  apply Work2.pairCovariance_of_strict_factorial Q (occupationLaw_invariant hX hs) hL
    (occupation_expectation hX hu hl)
  intro f b hb hf
  obtain ⟨w, hw₀, hw, hF, _⟩ := matched_anchored_pair hmatch f hb hf
  rw [← anchored_pair_expectation hX hu hs hl hm w f (anchoredPair w f) (anchoredPair_apply w f) hw hw₀,
    hmatch _ hF, reference_anchoredPair, hw₀, one_mul]
  push_cast
  rfl

theorem conclusions_of_triple_and_conditional_variance
    (hX : Measurable X) (hs : Stationary P X) (hu : UnitIntensity P X)
    (h₄ : LocalMoment P X 4) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported)
    (hmatch : Matches P X 2) (htriple : HasSum (Work2.triangleTerm (occupationLaw P X)) 0)
    (hvariance : (occupationLaw P X) (vacant 1) ≠ 0 →
      ProbabilityTheory.variance (occupationNat 0) (ProbabilityTheory.cond (occupationLaw P X) (vacant 1)) = 1/4) :
    (∀ᵐ ω ∂P, (X ω).Simple) ∧ PairConclusion P X :=
  conclusions_of_pair_triangle_and_conditional_variance hX hs hu h₄ hl
    (pair_covariance_from_matches hX hs hu (h₄.lower hX (by decide)) hl hmatch) htriple hvariance

theorem real_ergodic_of_triple (hX : Measurable X) (hs : Stationary P X)
    (he : RealErgodic P X) (hu : UnitIntensity P X)
    (hm : LocalMoment P X 3) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported)
    (hmatch : Matches P X 2) (htriple : HasSum (Work2.triangleTerm (occupationLaw P X)) 0) :
    ∀ᵐ ω ∂P, (X ω).Simple :=
  real_ergodic_reduction hX hs he hu hm hl _
    (pair_covariance_from_matches hX hs hu (hm.lower hX (by decide)) hl hmatch) htriple

end Work2.Model
