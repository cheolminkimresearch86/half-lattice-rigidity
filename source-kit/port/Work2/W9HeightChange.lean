module

public import Work2.W9DyadicAverage
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Exact Jacobian and explicit normalized density error on each dyadic physical
height block. The complex integrand may be an arbitrary integrable statistic. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Work2.Arithmetic
open W10 Model

def heightDerivative (s : ℝ) := (Real.log s+1)/(2*Real.pi)

private theorem phi_image_block {T : ℝ} (hT : 1≤T) :
    phi '' Ioc T (2*T)=Ioc (phi T) (phi (2*T)) := by
  have hT' : T≤2*T := by linarith
  ext u
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨phi_strict hT (hT.trans hs.1.le) hs.1,phi_strict.monotoneOn (hT.trans hs.1.le) (hT.trans hT') hs.2⟩
  · intro hu
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc hT' (f:=phi) (Real.continuous_mul_log.div_const _).continuousOn ⟨hu.1.le,hu.2⟩
    refine ⟨s,⟨lt_of_le_of_ne hs.1 ?_,hs.2⟩,eq⟩
    intro H
    exact hu.1.ne (H ▸ eq)

private theorem deriv_block {T s : ℝ} (hT : 1≤T) (hs : s∈Ioc T (2*T)) :
    0<heightDerivative s := div_pos (by linarith [Real.log_nonneg (hT.trans hs.1.le)]) (by positivity)

theorem height_block_jacobian {T : ℝ} (hT : 1≤T) (g : ℝ→ℂ) :
    (∫ u in Ioc (phi T) (phi (2*T)),g u) =
      ∫ s in Ioc T (2*T),(heightDerivative s:ℂ)*g (phi s) := by
  rw [←phi_image_block hT]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (fun s hs=> (phi_deriv (by linarith [hs.1] : 0<s)).hasDerivWithinAt)
    (phi_strict.injOn.mono (fun s hs=>hT.trans hs.1.le))]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  change |heightDerivative s| • _=_
  rw [abs_of_pos (deriv_block hT hs),Complex.real_smul]

private theorem multiply_bounded {μ : Measure ℝ} {g : ℝ→ℂ} (hg : Integrable g μ)
    {w : ℝ→ℝ} (hw : Measurable w) {C : ℝ} (hb : ∀ᵐ x ∂μ,|w x|≤C) :
    Integrable (fun x => (w x:ℂ)*g x) μ := by
  apply (hg.norm.const_mul C).mono' ((Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable.mul hg.1)
  filter_upwards [hb] with x hx
  change ‖(w x:ℂ)*g x‖≤C*‖g x‖
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private theorem derivative_measurable : Measurable heightDerivative :=
  (Real.measurable_log.add_const _).div_const _

theorem physical_integrable_of_unfolded {T : ℝ} (hT : 1≤T) {g : ℝ→ℂ}
    (hg : IntegrableOn g (Ioc (phi T) (phi (2*T)))) :
    IntegrableOn (fun s=>g (phi s)) (Ioc T (2*T)) := by
  rw [←phi_image_block hT] at hg
  have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
    (fun s hs=>(phi_deriv (by linarith [hs.1] : 0<s)).hasDerivWithinAt)
    (phi_strict.injOn.mono (fun s hs=>hT.trans hs.1.le)) g).mp hg
  have he : IntegrableOn (fun s=>(heightDerivative s:ℂ)*g (phi s)) (Ioc T (2*T)) :=
    hi.congr ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono (fun s hs=>by
      change |heightDerivative s| • _=_
      rw [abs_of_pos (deriv_block hT hs),Complex.real_smul]))
  have hb : ∀ᵐ s ∂volume.restrict (Ioc T (2*T)), |(heightDerivative s)⁻¹|≤2*Real.pi := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
    rw [abs_of_pos (inv_pos.mpr (deriv_block hT hs)),heightDerivative,inv_div,div_le_iff₀ (by linarith [Real.log_nonneg (hT.trans hs.1.le)])]
    nlinarith [mul_nonneg (by positivity : 0≤2*Real.pi) (Real.log_nonneg (hT.trans hs.1.le))]
  refine (multiply_bounded he derivative_measurable.inv hb).congr ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
  rw [←mul_assoc,←Complex.ofReal_mul,Pi.inv_apply,inv_mul_cancel₀ (deriv_block hT hs).ne',Complex.ofReal_one,one_mul]

private theorem block_span {T : ℝ} (hT : 0<T) :
    phi (2*T)-phi T=T*(Real.log T+2*Real.log 2)/(2*Real.pi) := by
  rw [phi,phi,Real.log_mul (by norm_num) hT.ne'];ring

theorem dyadic_jacobian_error {T s : ℝ} (hT : 1<T) (hs : s∈Ioc T (2*T)) :
    |T*heightDerivative s/(phi (2*T)-phi T)-1| ≤ (Real.log T)⁻¹ := by
  have ht : 0<T := by linarith
  have hlog := Real.log_pos hT
  have h2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have h2' := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
  have hden : 0<Real.log T+2*Real.log 2 := by linarith
  have hlo := Real.log_le_log ht hs.1.le
  have hhi := Real.log_le_log (ht.trans hs.1) hs.2
  rw [Real.log_mul (by norm_num) ht.ne'] at hhi
  have E : T*heightDerivative s/(phi (2*T)-phi T)-1=(Real.log s+1-(Real.log T+2*Real.log 2))/(Real.log T+2*Real.log 2) := by
    rw [heightDerivative,block_span ht];field_simp [ht.ne',Real.pi_ne_zero,hden.ne'] <;> ring
  rw [E,abs_div,abs_of_pos hden,←one_div]
  have h := abs_le.mpr (show -(1:ℝ)≤Real.log s+1-(Real.log T+2*Real.log 2) ∧ _≤1 from ⟨by linarith,by linarith⟩)
  exact (div_le_div_of_nonneg_right h hden.le).trans ((one_div_le_one_div_of_le hlog (by linarith)))

theorem dyadic_height_error {T : ℝ} (hT : 1<T) (g : ℝ→ℂ)
    (hg : IntegrableOn (fun s=>g (phi s)) (Ioc T (2*T))) :
    ‖dyadicAverage g T - (∫ s in Ioc T (2*T),g (phi s))/(T:ℂ)‖ ≤
      ((∫ s in Ioc T (2*T),‖g (phi s)‖)/T)/Real.log T := by
  let I := Ioc T (2*T)
  let D := phi (2*T)-phi T
  have hp : 0<T := by linarith
  have hl := Real.log_pos hT
  have hd : 0<D := sub_pos.mpr (phi_strict hT.le (by change 1≤2*T;linarith) (by linarith))
  have hb : ∀ᵐ s ∂volume.restrict I, |heightDerivative s| ≤ heightDerivative (2*T) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
    rw [abs_of_pos (deriv_block hT.le hs)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [Real.log_le_log (hp.trans hs.1) hs.2]
  have hI := multiply_bounded hg derivative_measurable hb
  let f (s : ℝ) := (heightDerivative s:ℂ)*g (phi s)/(D:ℂ)-g (phi s)/(T:ℂ)
  have hE : dyadicAverage g T-(∫ s in I,g (phi s))/(T:ℂ) = ∫ s in I,f s := by
    unfold dyadicAverage
    rw [height_block_jacobian hT.le,←integral_div,←integral_div,←integral_sub (hI.div_const (D:ℂ)) (hg.div_const (T:ℂ))]
  have hh {s : ℝ} (hs : s∈I) :
      ‖f s‖ ≤ ((Real.log T)⁻¹/T)*‖g (phi s)‖ := by
    have he : f s = ((T*heightDerivative s/D-1:ℝ):ℂ)*g (phi s)/(T:ℂ) := by
      simp only [f,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_one]
      field_simp [show (T:ℂ)≠0 by exact_mod_cast hp.ne', show (D:ℂ)≠0 by exact_mod_cast hd.ne'] <;> ring
    rw [he,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (dyadic_jacobian_error hT hs) (norm_nonneg _)) hp.le
  change ‖dyadicAverage g T - (∫ s in I,g (phi s))/(T:ℂ)‖ ≤ _
  rw [hE]
  calc
    _ ≤ ∫ s in I,‖f s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in I,((Real.log T)⁻¹/T)*‖g (phi s)‖ :=
      integral_mono_ae ((hI.div_const (D:ℂ)).sub (hg.div_const (T:ℂ))).norm (hg.norm.const_mul _)
        ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono (fun s hs=>hh hs))
    _ = _ := by rw [integral_const_mul];dsimp [I];ring

theorem dyadic_signed_height_integrable {n : ℕ} (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (F : SchwartzMap (Coordinates n) ℂ) {T : ℝ} (hT : 1≤T) :
    IntegrableOn (fun s=>signedTuple h F (phi s)) (Ioc T (2*T)) := by
  apply physical_integrable_of_unfolded hT
  have hi := (integrable_window_tuples h hg F (le_max_left 1 (phi (2*T)))).2
  apply hi.mono_set
  intro s hs
  have hp : 0≤phi T := div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hT)) (by positivity)
  exact ⟨hp.trans_lt hs.1,hs.2.trans (le_max_right _ _)⟩

theorem dyadic_signed_height_error {n : ℕ} (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (F : SchwartzMap (Coordinates n) ℂ) {T : ℝ} (hT : 1<T) :
    ‖dyadicAverage (signedTuple h F) T - (∫ s in Ioc T (2*T),signedTuple h F (phi s))/(T:ℂ)‖ ≤
      ((∫ s in Ioc T (2*T),‖signedTuple h F (phi s)‖)/T)/Real.log T :=
  dyadic_height_error hT _ (dyadic_signed_height_integrable h hg F hT.le)

/-- Finite second-moment averages imply bounded first-moment averages.
This elementary form suffices for the uniform O(1/log T) bound. -/
theorem block_first_moment_le_second {T : ℝ} (hT : 0<T) {f : ℝ→ℂ}
    (hi : IntegrableOn f (Ioc T (2*T))) (h2 : IntegrableOn (fun s=>‖f s‖^2) (Ioc T (2*T))) :
    (∫ s in Ioc T (2*T),‖f s‖)/T ≤ 1+(∫ s in Ioc T (2*T),‖f s‖^2)/T := by
  letI : IsFiniteMeasure (volume.restrict (Ioc T (2*T))) := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have H := integral_mono (μ:=volume.restrict (Ioc T (2*T))) hi.norm
    ((integrable_const (1:ℝ)).add h2) (fun s=>show ‖f s‖≤1+‖f s‖^2 by nlinarith [sq_nonneg (‖f s‖-1/2)])
  change (∫ s in Ioc T (2*T),‖f s‖)≤∫ s in Ioc T (2*T),1+‖f s‖^2 at H
  rw [integral_add (integrable_const (1:ℝ)) h2,setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,mul_one,
    max_eq_left (by linarith : 0≤2*T-T)] at H
  convert div_le_div_of_nonneg_right H hT.le using 1
  field_simp <;> ring

theorem dyadic_height_difference_tendsto (g : ℝ→ℂ)
    (hi : ∀ᶠ T : ℝ in atTop, IntegrableOn (fun s=>g (phi s)) (Ioc T (2*T)))
    {C : ℝ} (hC : ∀ᶠ T : ℝ in atTop, (∫ s in Ioc T (2*T),‖g (phi s)‖)/T ≤ C) :
    Tendsto (fun T : ℝ=>dyadicAverage g T-(∫ s in Ioc T (2*T),g (phi s))/(T:ℂ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul C
  simp only [mul_zero,Function.comp_apply] at h
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ h
  filter_upwards [hi,hC,eventually_gt_atTop (1:ℝ)] with T hiT hCT hT
  exact (dyadic_height_error hT _ hiT).trans (by simpa only [div_eq_mul_inv] using div_le_div_of_nonneg_right hCT (Real.log_pos hT).le)

/-- Explicit rational-input cutoff for the height Jacobian with a supplied
upper bound on the first moment of the statistic. -/
def heightChangeCutoffQ (C ε : ℚ) : ℕ := 3^(⌈C/ε⌉₊+1)

theorem height_change_cutoff_spec {C ε : ℚ} (hε : 0<ε) {T : ℝ}
    (hT : (heightChangeCutoffQ C ε:ℝ)≤T) (g : ℝ→ℂ)
    (hg : IntegrableOn (fun s=>g (phi s)) (Ioc T (2*T)))
    (hC : (∫ s in Ioc T (2*T),‖g (phi s)‖)/T ≤ (C:ℝ)) :
    ‖dyadicAverage g T-(∫ s in Ioc T (2*T),g (phi s))/(T:ℂ)‖ ≤ (ε:ℝ) := by
  let n := ⌈C/ε⌉₊
  have hx : (3:ℝ)^(n+1)≤T := by exact_mod_cast hT
  have hn : C/ε≤(n:ℚ) := Nat.le_ceil _
  have hl : 1≤Real.log 3 := by
    have h3 : Real.exp 1≤3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h3
  have hlog := Real.log_le_log (by positivity : 0<(3:ℝ)^(n+1)) hx
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hlog
  have hp : 1<T := lt_of_lt_of_le (by exact one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)) hx
  have he : 0<(ε:ℝ) := by exact_mod_cast hε
  have h' : (C:ℝ)/(ε:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  apply (dyadic_height_error hp g hg).trans
  apply (div_le_iff₀ (Real.log_pos hp)).2
  have hb : (n:ℝ)≤Real.log T := by nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0≤(n:ℝ)+1)]
  linarith [((div_le_iff₀ he).mp h'),mul_le_mul_of_nonneg_left hb he.le]

#eval heightChangeCutoffQ 2 (1/2)
#print axioms height_change_cutoff_spec
#print axioms dyadic_signed_height_integrable
#print axioms dyadic_signed_height_error
#print axioms block_first_moment_le_second
#print axioms dyadic_height_difference_tendsto
#print axioms height_block_jacobian
#print axioms physical_integrable_of_unfolded
#print axioms dyadic_jacobian_error
#print axioms dyadic_height_error
end Work2.Arithmetic
