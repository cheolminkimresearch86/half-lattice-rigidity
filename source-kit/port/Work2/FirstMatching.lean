module

public import Work2.Intensity
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

/-! Campbell's first-moment identity from unit intensity for every Schwartz
test. The single occurrence can have any multiplicity at its location. -/
noncomputable section
open MeasureTheory SchwartzMap ProbabilityTheory
namespace Work2.Model

private def singleOccurrence (C : Config) : (Fin 1 ↪ C.Label) ≃ C.Label where
  toFun e := e 0
  invFun l := ⟨fun _ => l, fun _ _ _ => Subsingleton.elim _ _⟩
  left_inv e := by
    apply DFunLike.ext
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  right_inv _ := rfl

theorem Config.factorial_one (C : Config) (F : SchwartzMap (Coordinates 1) ℂ)
    (hi : Integrable (fun x : ℝ => F (fun _ => x)) C.countingMeasure) :
    C.factorialSum F = ∫ x : ℝ, F (fun _ => x) ∂C.countingMeasure := by
  rw [C.countingMeasure_eq_labelSum] at hi ⊢
  rw [integral_sum_measure hi]
  simp only [integral_dirac]
  unfold factorialSum
  convert (singleOccurrence C).tsum_eq (fun l => F (fun _ => l.1)) using 1
  congr 1
  funext e
  apply congrArg F
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem first_factorial_expectation (hX : Measurable X) (hu : UnitIntensity P X)
    (F : SchwartzMap (Coordinates 1) ℂ) :
    (∫ ω, (X ω).factorialSum F ∂P) = ∫ x : Coordinates 1, F x := by
  let e := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  let f := compCLMOfContinuousLinearEquiv ℂ e.symm F
  let K : Kernel Ω ℝ := ⟨fun ω => (X ω).countingMeasure, Config.measurable_countingMeasure.comp hX⟩
  let L := Kernel.const Unit P
  have hμ : (K ∘ₖ L) () = volume := meanMeasure_eq_volume hX hu
  have hInt : Integrable f ((K ∘ₖ L) ()) := hμ ▸ f.integrable
  calc
    _ = ∫ ω, ∫ x, f x ∂K ω ∂L () := integral_congr_ae ((ae_integrable_schwartz hX hu).mono
      (fun ω h => (X ω).factorial_one F (h f)))
    _ = ∫ x, f x ∂(K ∘ₖ L) () := (ProbabilityTheory.Kernel.integral_comp hInt).symm
    _ = ∫ x, f x := by rw [hμ]
    _ = _ := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).integral_comp' F

theorem matches_one_of_unit_intensity (hX : Measurable X) (hu : UnitIntensity P X) :
    Matches P X 1 := by
  intro F _
  rw [first_factorial_expectation hX hu F]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have h : sineDensity x = 1 := by
    exact (Matrix.det_fin_one (fun i j : Fin 1 => Work2.sineKernel (x i-x j))).trans (by simp)
  change F x = F x * (sineDensity x : ℂ)
  rw [h]
  simp

#print axioms Config.factorial_one
#print axioms first_factorial_expectation
#print axioms matches_one_of_unit_intensity
end Work2.Model
