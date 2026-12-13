module

public import W14CertificateBridge
public import Work2.W9TensorRates
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! Numerical coefficient in the sec. 6 periodization estimate. The only
test input is an order-six decay constant. The low signed labels and the
sum over all distant cells are accounted for in the coefficient. -/
open Set MeasureTheory
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W10 Work2.Model

theorem low_unfolded_abs {t : ℝ} (ht : 0<t) (hu : t≤1) : |unfolded t|≤1 := by
  have h : t*Real.log t≤0 := mul_nonpos_of_nonneg_of_nonpos ht.le (Real.log_nonpos ht.le hu)
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at hi
  have hh := mul_le_mul_of_nonneg_left hi ht.le
  rw [mul_sub,mul_inv_cancel₀ ht.ne'] at hh
  rw [unfolded,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg h (by positivity)), ← neg_div,
    div_le_iff₀ (by positivity)]
  linarith [Real.pi_gt_three]

theorem actual_low_signed_card (rh : RiemannHypothesis) :
    (Fintype.card LowSigned:ℝ) ≤ 4000000000 := by
  simp only [LowSigned,Fintype.card_prod,Fintype.card_bool]
  exact_mod_cast (Nat.mul_le_mul_left 2 (actual_low_card rh))

theorem actual_low_radius (rh : RiemannHypothesis) :
    lowRadius (actual_normalizedCounting rh) ≤ 4000000000 := by
  unfold lowRadius
  refine (Finset.sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans ?_
  · intro p _
    have h := low_unfolded_abs p.2.1.property.1 p.2.1.property.2.1
    simp only [fullSignedLocation, Sum.elim_inl]
    split <;> simpa using h
  · simpa using actual_low_signed_card rh

theorem actual_weight_constant (rh : RiemannHypothesis) :
    weightConstant signedCellBoundQ ≤ 1800000000000000 := by
  have h := mul_le_mul_of_nonneg_left tailWeight_mass
    (show 0≤3*(signedCellBoundQ:ℝ) by norm_num [signedCellBoundQ])
  unfold weightConstant
  refine (add_le_add (actual_low_signed_card rh) h).trans ?_
  norm_num [signedCellBoundQ]

theorem endWeight_mass : (∫ u : ℝ,endWeight u) ≤ 4 := by
  refine (integral_mono endWeight_integrable integrable_inv_one_add_sq ?_).trans ?_
  · intro u
    change endWeight u ≤ (1+u^2)⁻¹
    rw [endWeight,←one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_abs u,abs_nonneg u])
  · rw [integral_univ_inv_one_add_sq]
    exact Real.pi_lt_four.le

def periodD (n : ℕ) (K : ℚ) : ℚ := 16*K*1800000000000000^n*(1+4000000000)^2

theorem periodD_nonneg (n : ℕ) {K : ℚ} (hK : 0≤K) : 0≤periodD n K := by
  unfold periodD
  positivity

theorem actual_period_decay {n : ℕ} (rh : RiemannHypothesis)
    (F : SchwartzMap (Coordinates n) ℂ) {K : ℚ} (hK : 0≤K)
    (hF : ∀ z, ‖F z‖ ≤ (K:ℝ)*∏ j,(1+‖z j‖)^(-(6:ℝ))) (V : ℝ) (hV : 1≤V) :
    ‖perTest F V - signedTest (actual_normalizedCounting rh) F V‖ ≤
      (periodD n K:ℝ)*(logFactor V)^n/V := by
  let h := actual_normalizedCounting rh
  let C := (signedCellBoundQ:ℝ)
  have hC : 0≤C := by norm_num [C,signedCellBoundQ]
  have hg := explicit_signed_cells rh
  have hw := weightConstant_nonneg hC
  have hk : 0≤(K:ℝ) := by exact_mod_cast hK
  let A := 2*(K:ℝ)*(weightConstant C)^n*(1+lowRadius h)^2
  let W := ∫ u : ℝ,endWeight u
  have hW : 0≤W := integral_nonneg endWeight_nonneg
  have hA : 0≤A := by dsimp [A];positivity
  have hD : A*(2*W) ≤ (periodD n K:ℝ) := by
    calc
      _ ≤ 2*(K:ℝ)*(1800000000000000:ℝ)^n*(1+4000000000)^2*(2*4) := by
        dsimp only [A]
        have hB := lowRadius_nonneg h
        gcongr
        · exact actual_weight_constant rh
        · exact actual_low_radius rh
        · exact endWeight_mass
      _ = _ := by unfold periodD; push_cast; ring
  have hv : 0<V := by linarith
  have hL := logFactor_one hv.le
  let M := A*(logFactor V)^n
  have hM : 0≤M := by dsimp [M];positivity
  have hi := integrable_window_tuples h ⟨C,hC,hg⟩ F hV
  have hnorm : ‖∫ u in Ioc 0 V,repeatTuple F V u-signedTuple h F u‖ ≤ M*(2*W) := by
    apply (norm_integral_le_integral_norm _).trans
    calc
      _ ≤ ∫ u in Ioc 0 V, M*(endWeight u+endWeight (V-u)) := by
        apply integral_mono_ae (hi.1.sub hi.2).norm ((endWeight_integrableOn V).const_mul M)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        apply (overlap_pointwise h F hk hF hC hV hg hu.1.le hu.2).trans
        have H := mul_le_mul_of_nonneg_left (margin_domination h hu.1.le hu.2)
          (show 0≤2*(K:ℝ)*(weightConstant C*logFactor V)^n by positivity)
        dsimp only [M,A]
        rw [mul_pow] at H
        convert H using 1 <;> ring
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_endWeights hv.le) hM
  rw [phase_realization F hv,signedTest,←sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv]
  change ‖(∫ u in Ioc 0 V,repeatTuple F V u) - ∫ u in Ioc 0 V,signedTuple h F u‖/V ≤ _
  rw [← integral_sub hi.1 hi.2]
  apply div_le_div_of_nonneg_right _ hv.le
  apply hnorm.trans
  rw [show M*(2*W) = A*(2*W)*(logFactor V)^n by dsimp [M];ring]
  exact mul_le_mul_of_nonneg_right hD (by positivity)

#print axioms actual_low_radius
#print axioms actual_weight_constant
#print axioms endWeight_mass
#print axioms actual_period_decay
end Work2.Arithmetic.CountBridge
