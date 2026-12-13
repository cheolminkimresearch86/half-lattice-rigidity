module
public import Work2.W9RationalCoefficients
public import Work2.W8Cutoffs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi

/-! Computable inputs to the weighted tensor approximation, using the same
order-six coordinate bound as periodization. No integration oracle is used to
compute the two integer bounds or the mesh sizes. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Finset
namespace Work2.Arithmetic
open Model

def tensorH (K : ℚ) : ℕ := ⌈K⌉₊
def tensorB (n : ℕ) (K : ℚ) : ℕ := tensorH K * 16^n
def tensorS (σ : ℚ) : ℕ := ⌈σ⁻¹⌉₊

theorem tensorS_spec {σ : ℚ} (hσ : 0 < σ) :
    0 < tensorS σ ∧ 1/(tensorS σ : ℝ) ≤ (σ : ℝ) := by
  have hp : 0 < (σ : ℝ) := by exact_mod_cast hσ
  have hi : (σ : ℝ)⁻¹ ≤ (tensorS σ : ℝ) := by
    rw [← Rat.cast_inv]
    exact_mod_cast Nat.le_ceil (σ⁻¹)
  have ht := lt_of_lt_of_le (inv_pos.mpr hp) hi
  exact ⟨by exact_mod_cast ht, by rw [one_div]; exact inv_le_comm₀ ht hp |>.mpr hi⟩

variable {n : ℕ} {K σ : ℚ}

theorem tensorH_spec (F : SchwartzMap (Coordinates n) ℂ) (_hK : 0 ≤ K)
    (hF : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ))) (x : Coordinates n) :
    ‖F x‖ ≤ (tensorH K : ℝ)*∏ i,(1+‖x i‖)^(-(4:ℝ)) := by
  refine (hF x).trans (mul_le_mul ?_ ?_ (prod_nonneg (fun _ _ => by positivity)) (by positivity))
  · exact_mod_cast Nat.le_ceil K
  · exact prod_le_prod₀ (fun _ _ => by positivity)
      (fun _ _ => Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _))
        (by norm_num))

private theorem tensor_decay_majorant (x : ℝ) :
    (1+‖x‖)^(-(4:ℝ)) ≤ (1+x^2)⁻¹ := by
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _))
    (show -(4:ℝ) ≤ -2 by norm_num)) ?_
  rw [Real.rpow_neg (by positivity), show (1+‖x‖)^(2:ℝ) = (1+‖x‖)^2 from Real.rpow_natCast _ 2,
    Real.norm_eq_abs]
  exact inv_anti₀ (by positivity) (by nlinarith [sq_abs x, abs_nonneg x])

theorem tensor_fourier_sup (F : SchwartzMap (Coordinates n) ℂ) (H : ℕ)
    (hF : ∀ x, ‖F x‖ ≤ (H:ℝ)*∏ i,(1+‖x i‖)^(-(4:ℝ))) (ξ : Coordinates n) :
    ‖fourier F ξ‖ ≤ (H:ℝ)*4^n := by
  have hi : Integrable (fun x : Coordinates n => ∏ i, (1+(x i)^2)⁻¹) :=
    Integrable.fintype_prod (fun _ : Fin n => integrable_inv_one_add_sq)
  unfold Model.fourier
  refine (norm_integral_le_of_norm_le (hi.const_mul (H:ℝ)) (ae_of_all _ ?_)).trans ?_
  · intro x
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (hF x).trans (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => by positivity)
      (fun i _ => tensor_decay_majorant (x i))) (Nat.cast_nonneg _))
  · rw [integral_const_mul,integral_fintype_prod_volume_eq_prod (E:=fun _ : Fin n => ℝ)
       (fun _ x => (1+x^2)⁻¹)]
    simp only [integral_univ_inv_one_add_sq, prod_const, card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le _)
      (Nat.cast_nonneg _)

theorem tensorB_spec (F : SchwartzMap (Coordinates n) ℂ) (hK : 0 ≤ K)
    (hF : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ)))
    (hbox : ∀ ξ ∈ Function.support (fourier F), bandwidth ξ ≤ 2) :
    (∫ u, ‖fourier F u‖) ≤ (tensorB n K : ℝ) := by
  have hi : Integrable (fun ξ : Coordinates n => ∏ i, Cutoffs.box 2 (ξ i)) :=
    Integrable.fintype_prod (fun _ : Fin n => Cutoffs.box_integrable 2)
  refine (integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _))
    (hi.const_mul ((tensorH K:ℝ)*4^n)) (ae_of_all _ ?_)).trans_eq ?_
  · intro ξ
    dsimp only
    by_cases hx : fourier F ξ = 0
    · rw [hx,norm_zero]
      exact mul_nonneg (by positivity) (prod_nonneg fun i _ => Cutoffs.box_nonneg _ _)
    have hh (i : Fin n) : Cutoffs.box 2 (ξ i) = 1 := by
      have hξ : |ξ i| ≤ 2 := (single_le_sum (fun j _ => abs_nonneg (ξ j))
        (mem_univ i)).trans (hbox ξ hx)
      exact Set.indicator_of_mem (show ξ i ∈ Set.Icc (-2:ℝ) 2 from abs_le.mp hξ) _
    simp only [hh,prod_const_one,mul_one]
    exact tensor_fourier_sup F _ (tensorH_spec F hK hF) ξ
  · rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (E:=fun _ : Fin n => ℝ)
       (fun _ x => Cutoffs.box 2 x)]
    simp only [Cutoffs.box_integral 2 (by norm_num), prod_const, card_univ, Fintype.card_fin,
      tensorB, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [mul_assoc,←mul_pow]
    norm_num

theorem tensor_rate_inputs (F : SchwartzMap (Coordinates n) ℂ) (hK : 0 ≤ K)
    (hF : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ))) (hσ : 0 < σ)
    (hm : ∀ ξ ∈ Function.support (fourier F), bandwidth ξ ≤ 2-(σ:ℝ)) :
    0 < tensorS σ ∧
    (∀ x, ‖F x‖ ≤ (tensorH K : ℝ)*∏ i,(1+‖x i‖)^(-(4:ℝ))) ∧
    (∫ u, ‖fourier F u‖) ≤ (tensorB n K : ℝ) ∧
    (∀ ξ ∈ Function.support (fourier F), bandwidth ξ ≤ 2-1/(tensorS σ:ℝ)) := by
  have h := tensorS_spec hσ
  have hp : 0 < (σ : ℝ) := by exact_mod_cast hσ
  exact ⟨h.1, tensorH_spec F hK hF, tensorB_spec F hK hF
    (fun ξ hξ => (hm ξ hξ).trans (sub_le_self _ hp.le)),
    fun ξ hξ => (hm ξ hξ).trans (sub_le_sub_left h.2 _)⟩

#print axioms tensorS_spec
#print axioms tensorH_spec
#print axioms tensor_fourier_sup
#print axioms tensorB_spec
#print axioms tensor_rate_inputs
end Work2.Arithmetic
