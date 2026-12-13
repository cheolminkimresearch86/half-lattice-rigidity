module
public import Work2.W14TensorGrid
@[expose] public section

/-! Transfer a finite list of dyadic physical tensor estimates to an error
bound for a joint strict test. The requested tensor precision, mesh
denominator, taper denominator and retained indices are all discrete data.
The hypotheses exposing the moment and tensor estimates remain explicit. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Finset
namespace Work2.Arithmetic
open Model

variable {n : ℕ} {K σ : ℚ}

private theorem physical_finite_sum_error {I : Type*} [Fintype I]
    (S R : SchwartzMap (Coordinates n) ℂ →ₗ[ℂ] ℂ)
    (G : I → SchwartzMap (Coordinates n) ℂ) (c : I → ℂ)
    {b δ : ℝ} (hd : 0 ≤ δ) (hc : (∑ j, ‖c j‖) ≤ b)
    (hG : ∀ j, ‖S (G j)-R (G j)‖ ≤ δ) :
    ‖S (∑ j,c j • G j)-R (∑ j,c j • G j)‖ ≤ δ*b := by
  simp only [map_sum,map_smul,smul_eq_mul,←sum_sub_distrib,←mul_sub]
  refine (_root_.norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc hd)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hG j) (norm_nonneg _)

private theorem physical_quadrature_error (h : normalizedCounting)
    (F : SchwartzMap (Coordinates n) ℂ) (hK : 0 ≤ K)
    (hF : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ))) (hσ : 0 < σ)
    (hm : ∀ ξ ∈ Function.support (fourier F), bandwidth ξ ≤ 2-(σ:ℝ))
    (e : ℕ) (he : 0<e) {T : ℝ} (ht : 1<T) (hg : GridAccuracy h n K σ e T) :
    ∃ Q : SchwartzMap (Coordinates n) ℂ,
      (∀ x, ‖(F-Q) x‖ ≤ 1/(e:ℝ)*∏ i,(1+‖x i‖)^(-(4:ℝ))) ∧
      ‖physicalTest h Q T - sineTest Q‖ ≤ 1/(e:ℝ)*(tensorB n K:ℝ) := by
  let D := physicalTaper n K σ e
  let M := physicalMesh n K σ e
  let a := 1/(D:ℝ)
  let s := 1/(tensorS σ:ℝ)
  obtain ⟨hd,hM,hmargin⟩ := physical_mesh_sizes n K hσ e
  have ha : 0<a := by dsimp [a,D]; positivity
  have hG := retained_strict_tensor (n:=n) (K:=M) ha hmargin
  choose G hS hp using hG
  let I := ↥(retained (n:=n) M s)
  let c := fun j : I => (∫ u in gridBox M j.val, fourier F u)
  have hclose := physical_product_rate F hK hF hσ hm e he
  refine ⟨∑ j : I,c j • G j,?_,?_⟩
  · intro x
    convert hclose x using 2
    apply congrArg (F x-·)
    let ev : SchwartzMap (Coordinates n) ℂ →+ ℂ := ⟨⟨fun S => S x,rfl⟩, fun _ _ => rfl⟩
    change ev (∑ j : I,c j • G j)=_
    rw [map_sum,quadrature,mul_sum]
    apply sum_congr rfl
    intro j _
    change c j*G j x=_
    simp only [hp,c,taper,prod_mul_distrib,←coordinate_phase_product,Complex.ofReal_prod]
    dsimp only [D,a]
    ring
  · have hB := (tensor_rate_inputs F hK hF hσ hm).2.2.1
    have hc : (∑ j : I, ‖c j‖) ≤ (tensorB n K:ℝ) := (tensor_coefficient_sum F M s).trans hB
    refine physical_finite_sum_error (physicalFunctional n h T ht) (sineFunctional n)
      G c (by positivity) hc ?_
    intro j
    exact hg j.val (by rw [tensorGridQ_eq]; exact j.property) (G j) (hS j) (hp j)

/-- Quantitative version of the physical tensor extension in every arity. -/
theorem physical_tensor_transfer (h : normalizedCounting)
    (F : SchwartzMap (Coordinates n) ℂ) (hK : 0 ≤ K)
    (hF : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ))) (hσ : 0 < σ)
    (hm : ∀ ξ ∈ Function.support (fourier F), bandwidth ξ ≤ 2-(σ:ℝ))
    (C E : ℕ) (hE : 0<E) {T : ℝ} (ht : 1<T)
    (hC : physicalMeanWeight h n T ≤ (C:ℝ))
    (hg : GridAccuracy h n K σ (tensorPrecision n K C E) T) :
    ‖physicalTest h F T - sineTest F‖ < 1/(E:ℝ) := by
  let e := tensorPrecision n K C E
  have he : 0<e := tensorPrecision_pos _ _ _ _
  let δ := 1/(e:ℝ)
  have hd : 0<δ := by dsimp [δ];positivity
  obtain ⟨Q,hQ,hq⟩ := physical_quadrature_error h F hK hF hσ hm e he ht hg
  let S := physicalFunctional n h T ht
  let R := sineFunctional n
  have h₁ : ‖S (F-Q)‖ ≤ δ*(C:ℝ) := (physical_functional_decay h _ ht hd.le hQ).trans
    (mul_le_mul_of_nonneg_left hC hd.le)
  have h₂ : ‖R (F-Q)‖ ≤ δ*4^n := (sine_functional_decay _ hQ).trans
    (mul_le_mul_of_nonneg_left (referenceWeight_bound _) hd.le)
  rw [map_sub] at h₁ h₂
  change ‖S Q-R Q‖ ≤ δ*(tensorB n K:ℝ) at hq
  change ‖S F-R F‖ < _
  calc
    _ ≤ ‖S F-S Q‖ + (‖S Q-R Q‖ + ‖R Q-R F‖) := by
      apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      exact add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ δ*C+(δ*(tensorB n K:ℝ)+δ*4^n) := by
      rw [norm_sub_rev (R Q)]
      exact add_le_add h₁ (add_le_add hq h₂)
    _ = ((C:ℝ)+tensorB n K+4^n)/e := by dsimp [δ];ring
    _ < _ := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
      exact_mod_cast (show E*(C+tensorB n K+4^n) < e by dsimp [e,tensorPrecision];omega)

#print axioms physical_tensor_transfer
end Work2.Arithmetic
