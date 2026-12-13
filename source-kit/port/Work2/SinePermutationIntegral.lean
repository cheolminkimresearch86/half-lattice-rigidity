module

public import Work2.W13SineTrace
public import Work2.SquareTest

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Exact Fourier cube integral for each permutation term of the mixed
sine factorial density. This identity holds for every dimension, without
a band restriction. The cumulant cancellation is a separate problem. -/
noncomputable section
open MeasureTheory Set Finset
open scoped FourierTransform
namespace Work2.Arithmetic
open Model

theorem sine_cycle_integral {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → SchwartzMap ℝ ℂ) :
    (∫ x : Coordinates n, (∏ i, f i (x i)) * ∏ i, (sineKernel (x (σ i)-x i):ℂ)) =
    ∫ ξ : Coordinates n, (∏ i, sineBandIndicator (ξ i)) * ∏ i, 𝓕 (f i) (ξ i-ξ (σ.symm i)) := by
  have hF : Integrable (fun x : Coordinates n => ∏ i, f i (x i)) :=
    Integrable.fintype_prod (fun i => (f i).integrable)
  rw [(sine_permutation_trace σ _ hF).2.2]
  simp_rw [fourier_coordinate_tensor (fun i => (f i : ℝ → ℂ)), SchwartzMap.fourier_coe]

theorem sine_factorial_tensor_formula {n : ℕ} (f : Fin n → SchwartzMap ℝ ℂ) :
    (∫ x : Coordinates n, (∏ i, f i (x i))*(sineDensity x:ℂ)) =
    ∑ σ : Equiv.Perm (Fin n), ((σ.sign:ℤ):ℂ) * ∫ ξ : Coordinates n,
      (∏ i, sineBandIndicator (ξ i)) * ∏ i, 𝓕 (f i) (ξ i-ξ (σ.symm i)) := by
  have hF : Integrable (fun x : Coordinates n => ∏ i, f i (x i)) :=
    Integrable.fintype_prod (fun i => (f i).integrable)
  rw [sine_determinant_trace _ hF]
  simp_rw [fourier_coordinate_tensor (fun i => (f i : ℝ → ℂ)), SchwartzMap.fourier_coe]

#print axioms sine_cycle_integral
#print axioms sine_factorial_tensor_formula
end Work2.Arithmetic
