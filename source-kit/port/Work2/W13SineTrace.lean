module

public import Work2.SineBandDefinition
public import Work2.W8CutoffFourier
public import Work2.Model
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! The all-dimensional sine trace. Both physical and Fourier integrability
are obtained from one absolute double integral. No product decomposition,
smoothness or support restriction is imposed on the input function. -/

noncomputable section
open MeasureTheory Set Finset
namespace Work2.Arithmetic
open Model

private theorem traceWave_inverse (x : ℝ) :
    (sineKernel x : ℂ) = ∫ t, sineBandIndicator t * modulation t x := by
  rw [← Cutoffs.inverse_halfbox]
  unfold Cutoffs.inverse sineBandIndicator
  simp only [mul_comm]

private theorem phase_reindex {n : ℕ} (σ : Equiv.Perm (Fin n)) (x ξ : Coordinates n) :
    (∏ i, modulation (ξ i) (x (σ i)-x i)) =
    Complex.exp (((-2 * Real.pi * ∑ i, x i * (ξ i-ξ (σ.symm i)) : ℝ) : ℂ) * Complex.I) := by
  unfold modulation
  rw [←Complex.exp_sum, ←Finset.sum_mul, ←Complex.ofReal_sum]
  congr 3
  rw [Finset.mul_sum]
  simp only [mul_sub,Finset.sum_sub_distrib]
  have h := Equiv.sum_comp σ (fun i => 2*Real.pi*ξ (σ.symm i)*x i)
  simp only [Equiv.symm_apply_apply] at h
  rw [h]
  conv_rhs =>
    rw [← Finset.sum_sub_distrib]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Fourier cube formula for one permutation of the sine determinant.
The middle conjunct supplies absolute integrability before further changes
of variables. All fixed points and all two-cycles are included. -/
theorem sine_permutation_trace {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : Coordinates n → ℂ)
    (hF : Integrable F) :
    Integrable (fun x : Coordinates n => F x * ∏ i, (sineKernel (x (σ i)-x i):ℂ)) ∧
    Integrable (fun ξ : Coordinates n => (∏ i, sineBandIndicator (ξ i)) *
      Model.fourier F (fun i => ξ i-ξ (σ.symm i))) ∧
    (∫ x : Coordinates n, F x * ∏ i, (sineKernel (x (σ i)-x i):ℂ)) =
    ∫ ξ : Coordinates n, (∏ i, sineBandIndicator (ξ i)) *
      Model.fourier F (fun i => ξ i-ξ (σ.symm i)) := by
  let Q := fun ξ : Coordinates n => ∏ i, sineBandIndicator (ξ i)
  let W := fun (x ξ : Coordinates n) => ∏ i, modulation (ξ i) (x (σ i)-x i)
  let H := fun p : Coordinates n × Coordinates n => (F p.1 * Q p.2) * W p.1 p.2
  have hwm (p : Coordinates n × Coordinates n) : ‖W p.1 p.2‖ = 1 := by
    simp [W, norm_prod]
  have hmW : Continuous (Function.uncurry W) := by unfold Function.uncurry W modulation; fun_prop
  have hQ : Integrable Q := Integrable.fintype_prod (fun _ : Fin n => (Cutoffs.box_integrable (1/2)).ofReal)
  have hH : Integrable H (volume.prod volume) := by
    apply (hF.norm.mul_prod hQ.norm).mono' ((hF.mul_prod hQ).aestronglyMeasurable.mul
      hmW.aestronglyMeasurable)
    exact ae_of_all _ fun p => by
      change ‖(F p.1*Q p.2)*W p.1 p.2‖≤‖F p.1‖*‖Q p.2‖
      rw [norm_mul,hwm,mul_one,norm_mul]
  have ha (x : Coordinates n) :
      (∫ ξ, H (x,ξ)) = F x * ∏ i, (sineKernel (x (σ i)-x i):ℂ) := by
    dsimp only [H,Q,W]
    simp_rw [mul_assoc, ←Finset.prod_mul_distrib]
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (E := fun _ : Fin n => ℝ)
      (fun i z => sineBandIndicator z * modulation z (x (σ i)-x i))]
    simp_rw [traceWave_inverse]
  have he (ξ : Coordinates n) : (∫ x, H (x,ξ)) =
      Q ξ * Model.fourier F (fun i => ξ i-ξ (σ.symm i)) := by
    rw [Model.fourier, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [H,W]
    rw [phase_reindex]
    ring
  have hl := hH.integral_prod_left
  have hr := hH.integral_prod_right
  have hs := (integral_prod _ hH).symm.trans (integral_prod_symm _ hH)
  simp_rw [ha] at hl hs
  simp_rw [he] at hr hs
  exact ⟨hl, hr, hs⟩

/-- The full factorial-density trace for arbitrary integrable joint tests. -/
theorem sine_determinant_trace {n : ℕ} (F : Coordinates n → ℂ) (hF : Integrable F) :
    (∫ x : Coordinates n, F x * (sineDensity x:ℂ)) =
    ∑ σ : Equiv.Perm (Fin n), ((σ.sign:ℤ):ℂ) * ∫ ξ : Coordinates n,
      (∏ i, sineBandIndicator (ξ i)) * Model.fourier F (fun i => ξ i-ξ (σ.symm i)) := by
  let cycle := fun (σ : Equiv.Perm (Fin n)) (x : Coordinates n) => ∏ i, (sineKernel (x (σ i)-x i):ℂ)
  have hC (σ : Equiv.Perm (Fin n)) : Integrable (fun x => F x*cycle σ x) :=
    (sine_permutation_trace σ F hF).1
  have he (x : Coordinates n) : (sineDensity x:ℂ) =
      ∑ σ : Equiv.Perm (Fin n), ((σ.sign:ℤ):ℂ)*cycle σ x := by
    unfold sineDensity
    rw [Matrix.det_apply']
    push_cast
    rfl
  simp_rw [he,Finset.mul_sum]
  have hmul (σ : Equiv.Perm (Fin n)) (x : Coordinates n) : F x*(((σ.sign:ℤ):ℂ)*cycle σ x) =
    ((σ.sign:ℤ):ℂ)*(F x*cycle σ x) := by ring
  simp_rw [hmul]
  rw [integral_finsetSum _ (fun σ _ => (hC σ).const_mul _)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_const_mul]
  exact congrArg (((σ.sign:ℤ):ℂ) * ·) (sine_permutation_trace σ F hF).2.2

#print axioms sine_permutation_trace
#print axioms sine_determinant_trace

end Work2.Arithmetic
