module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

@[expose] public section

/-! Uniqueness in the Herglotz step of Section 2 and its conditional counterpart
in Section 5. Both require uniqueness for finite measures on a frequency circle. -/

open MeasureTheory Set BoundedContinuousFunction

namespace Work2

theorem circle_measure_ext_fourier {T : ℝ} [Fact (0 < T)]
    (μ ν : Measure (AddCircle T)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ j : ℤ, (∫ x, fourier j x ∂μ) = ∫ x, fourier j x ∂ν) : μ = ν := by
  let B := (fourierSubalgebra (T := T)).comap (toContinuousMapStarₐ ℂ)
  have sep : (B.map (toContinuousMapStarₐ ℂ)).SeparatesPoints := by
    intro x y hxy
    obtain ⟨f, ⟨g, hg, rfl⟩, hne⟩ := fourierSubalgebra_separatesPoints (T := T) hxy
    refine ⟨g, ⟨g, ?_, rfl⟩, hne⟩
    exact ⟨mkOfCompact g, hg, rfl⟩
  apply ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable sep
  intro f hf
  have hmem : f.toContinuousMap ∈ Submodule.span ℂ (range (fourier (T := T))) := by
    rw [← fourierSubalgebra_coe]
    exact hf
  have hi (m : Measure (AddCircle T)) [IsFiniteMeasure m] (g : C(AddCircle T, ℂ)) :
      Integrable g m := BoundedContinuousFunction.integrable m (mkOfCompact g)
  let P (g : C(AddCircle T, ℂ)) := (∫ x, g x ∂μ) = ∫ x, g x ∂ν
  change P f.toContinuousMap
  suffices hspan : ∀ (g : C(AddCircle T, ℂ)),
      g ∈ Submodule.span ℂ (range (fourier (T := T))) → P g from hspan _ hmem
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg => obtain ⟨j, rfl⟩ := hg; exact h j
  | zero => simp [P]
  | add g t _ _ h₁ h₂ =>
    simp only [P, ContinuousMap.add_apply, integral_add (hi _ _) (hi _ _)] at *
    rw [h₁, h₂]
  | smul a g _ hg =>
    simp only [P, ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul] at *
    rw [hg]

#print axioms circle_measure_ext_fourier

end Work2
