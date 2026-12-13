module

public import W15FourierWeil

@[expose] public section

/-! A uniform real-axis and gamma error for the eighth-moment test.
The majorant has narrower support than the radius 1/2 used for this error.
Its true bandwidth 51/800 remains available for frequency separation. -/
open MeasureTheory Set
open scoped FourierTransform
namespace Work2.Arithmetic
open Cutoffs

def momentEightA : ℚ := 2*decayBudgetQ 4 (1/800)

theorem momentEightA_nonneg : 0≤momentEightA :=
  mul_nonneg (by norm_num) (decayBudgetQ_nonneg _ _)

theorem moment_eight_decay (x : ℝ) :
    ‖momentMajorant 8 (by decide) x‖ ≤ (momentEightA:ℝ)/(1+|x|)^4 := by
  rw [momentMajorant_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (momentWeight_nonneg _ _)]
  unfold momentWeight
  have hχ := chi_budget 4 (by norm_num : (0:ℚ)<1/800) x
  have he : ((1/800:ℚ):ℝ)*x = x/(100*((8:ℕ):ℝ)) := by push_cast; ring
  rw [he] at hχ
  have hl (y : ℝ) : sineKernel y^2 ≤ 1 := by
    rw [←sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one _)
  apply (mul_le_mul (mul_le_of_le_one_right (by norm_num : (0:ℝ)≤2) (hl _))
      hχ (chi_nonneg _) (by norm_num)).trans_eq
  rw [momentEightA,Rat.cast_mul,Rat.cast_ofNat,mul_div_assoc]

theorem moment_eight_l1 :
    (∫ x, ‖momentMajorant 8 (by decide) x‖) ≤ 32 := by
  have he (x : ℝ) : ‖momentMajorant 8 (by decide) x‖ = momentWeight 8 x := by
    rw [momentMajorant_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (momentWeight_nonneg _ _)]
  simp_rw [he]
  exact (momentWeight_integral _ (by decide : 0<8)).trans (by norm_num)

theorem moment_eight_mean : ‖∫ x,momentMajorant 8 (by decide) x‖ ≤ 32 :=
  (norm_integral_le_integral_norm _).trans moment_eight_l1

theorem moment_eight_fourier (x : ℝ) : ‖𝓕 (momentMajorant 8 (by decide):ℝ→ℂ) x‖ ≤ 32 :=
  (Real.norm_fourier_le_integral_norm _ _).trans moment_eight_l1

theorem moment_eight_band :
    tsupport (𝓕 (momentMajorant 8 (by decide):ℝ→ℂ)) ⊆ Icc (-(1/2)) (1/2) := by
  exact (momentMajorant_band _ _).trans (Icc_subset_Icc (by norm_num) (by norm_num))

theorem moment_eight_weil_constant :
    explicitWeilConstant (momentMajorant 8 (by decide)) (1/2) (1/4) 4 ≤ 4188*(momentEightA:ℝ) := by
  have ha : 0 ≤ (momentEightA:ℝ) := by exact_mod_cast momentEightA_nonneg
  have hs := effective_second_fourier_l1 _ ha moment_eight_decay (by norm_num : (0:ℝ)≤1/2) moment_eight_band
  have hg := effective_gamma_l1 _ ha moment_eight_decay
  unfold explicitWeilConstant
  rw [show ⌈(1/2:ℝ)/2⌉₊+1 = 2 by norm_num; exact (Nat.ceil_eq_iff (by decide)).2 (by norm_num)]
  dsimp only
  norm_num
  linarith

theorem moment_eight_weil (rh : RiemannHypothesis) {T s : ℝ} (ht : (3:ℝ)^8 ≤ T)
    (hs : s ∈ Ioc (T/4) (4*T)) :
    ‖physicalZeroStatistic (CountBridge.actual_normalizedCounting rh) (momentMajorant 8 (by decide)) s T -
      (∫ x,momentMajorant 8 (by decide) x) - primeSeries T (𝓕 (momentMajorant 8 (by decide):ℝ→ℂ)) s‖ ≤
        4200*(momentEightA:ℝ) := by
  have ha : 0 ≤ (momentEightA:ℝ) := by exact_mod_cast momentEightA_nonneg
  obtain ⟨he,hl⟩ := effective_height ht
  have hw : s ∈ Icc ((1/4)*T) (4*T) := ⟨by linarith [hs.1],hs.2⟩
  apply (Weil.Native.actual_weil_local_bound rh _ (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (0:ℝ)<1/4) (by norm_num : (1/4:ℝ)<4) moment_eight_band he hw).trans
  apply (div_le_iff₀ (by linarith : 0<Real.log T)).mpr
  exact moment_eight_weil_constant.trans ((by linarith : 4188*(momentEightA:ℝ) ≤ 4200*(momentEightA:ℝ)).trans
    (le_mul_of_one_le_right (by positivity) hl))

#print axioms moment_eight_decay
#print axioms moment_eight_mean
#print axioms moment_eight_fourier
#print axioms moment_eight_weil_constant
#print axioms moment_eight_weil
end Work2.Arithmetic
