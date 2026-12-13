module

public import Work2.Conclusion
public import Work2.ConditionalCollision
public import Work2.LocalMoments

@[expose] public section

/-! Identification of the three remaining analytic inputs to Theorem 1.
The restricted sine correlations must imply these inputs. They are separate
proof obligations, visible as arguments of this reduction. -/
open MeasureTheory ProbabilityTheory
open Work2.Windows
namespace Work2.Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Config}

theorem conclusions_of_pair_triangle_and_conditional_variance
    (hX : Measurable X) (hs : Stationary P X) (hu : UnitIntensity P X)
    (h₄ : LocalMoment P X 4) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported)
    (hpair : PairCovarianceFormula (occupationLaw P X) (collision (occupationLaw P X)))
    (htriple : HasSum (Work2.triangleTerm (occupationLaw P X)) 0)
    (hvariance : (occupationLaw P X) (vacant 1) ≠ 0 →
      variance (occupationNat 0) (cond (occupationLaw P X) (vacant 1)) = 1/4) :
    (∀ᵐ ω ∂P, (X ω).Simple) ∧ PairConclusion P X := by
  let Q := occupationLaw P X
  letI : IsProbabilityMeasure Q := occupationLaw_probability hX
  have h₃ : LocalMoment P X 3 := h₄.lower hX (by decide)
  have hshift := occupationLaw_invariant hX hs
  have hc := Work2.ae_confinement_of_triangle Q hshift htriple (occupationLaw_moment hX h₃)
  have hv := collision_quarter_of_conditional_variance Q (collision Q) rfl hshift
    (fun i => occupation_memLp_two hX h₃ (i:ℤ)) hpair (hc.mono fun _ h => h.2) hvariance
  exact pair_and_simplicity_of_collision_value hX hs hu h₃ hl hpair hv
end Work2.Model
