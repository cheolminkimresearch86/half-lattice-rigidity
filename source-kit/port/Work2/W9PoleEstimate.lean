module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic

@[expose] public section

/-! The two polar evaluations in the local explicit formula. The analytic
continuation of a test is defined by its compactly supported Fourier data. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff FourierTransform
namespace Work2.Arithmetic

def laplaceTest (G : ℝ→ℂ) (w : ℂ) : ℂ := ∫ x : ℝ, Complex.exp (w*x)*G x

private theorem smooth_integral (G : ℝ→ℂ) {b : ℝ} (hG : ContDiff ℝ ∞ G)
    (hs : Function.support G⊆Icc (-b) b) (w : ℂ) (j : ℕ) :
    laplaceTest (iteratedDeriv j G) w = (-w)^j*laplaceTest G w := by
  have hC : HasCompactSupport G :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hs isClosed_Icc)
  let φ := fun x : ℝ => Complex.exp (w*x)
  have hφ : Continuous φ := by unfold φ;fun_prop
  have hφ' (x : ℝ) : HasDerivAt φ (w*φ x) x := by
    have hoog : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 x := by simpa using (hasDerivAt_id x).ofReal_comp
    have H := (hoog.const_mul w).cexp
    simpa [φ,mul_comm] using H
  have CC (n : ℕ) : HasCompactSupport (iteratedDeriv n G) := by
    induction n with
    | zero => simpa using hC
    | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv
  have hh (n : ℕ) : (n:WithTop ℕ∞)≤∞ := by exact_mod_cast (le_top : (n:ℕ∞)≤⊤)
  have hi (n : ℕ) : Integrable (φ * iteratedDeriv n G) :=
    (hφ.mul (hG.continuous_iteratedDeriv n (hh n))).integrable_of_hasCompactSupport (CC n).mul_left
  induction j with
  | zero => simp
  | succ j ih =>
    have hd (x : ℝ) : HasDerivAt (iteratedDeriv j G) (iteratedDeriv (j+1) G x) x := by
      rw [iteratedDeriv_succ]
      exact (hG.differentiable_iteratedDeriv j (by exact_mod_cast (WithTop.coe_lt_top j : (j:ℕ∞)<⊤)) x).hasDerivAt
    have hj' : Integrable ((fun x => w*φ x) * iteratedDeriv j G) := by
      simpa only [Pi.mul_def,mul_assoc] using (hi j).const_mul w
    have H := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hφ' x) (fun x _ => hd x) (hi (j+1)) hj' (hi j)
    simp_rw [mul_assoc, integral_const_mul] at H
    change laplaceTest (iteratedDeriv (j+1) G) w = -(w*laplaceTest (iteratedDeriv j G) w) at H
    rw [H,ih,pow_succ];ring

theorem laplaceTest_bound (G : ℝ→ℂ) {b : ℝ} (hG : ContDiff ℝ ∞ G)
    (hs : Function.support G⊆Icc (-b) b) (w : ℂ) (j : ℕ) :
    ‖w‖^j*‖laplaceTest G w‖ ≤ (∫ x : ℝ, ‖iteratedDeriv j G x‖)*Real.exp (|w.re| * b) := by
  have hs' (n : ℕ) : Function.support (iteratedDeriv n G)⊆Icc (-b) b := by
    induction n with
    | zero => simpa using hs
    | succ n ih => rw [iteratedDeriv_succ];exact support_deriv_subset.trans (closure_minimal ih isClosed_Icc)
  have hD (x : ℝ) : ‖Complex.exp (w*x)*iteratedDeriv j G x‖ ≤ ‖iteratedDeriv j G x‖*Real.exp (|w.re| * b) := by
    by_cases h : iteratedDeriv j G x=0
    · simp [h]
    have hx := abs_le.mpr (hs' j h)
    rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  have hJ : Integrable (iteratedDeriv j G) :=
    (hG.continuous_iteratedDeriv j (by exact_mod_cast (le_top : (j:ℕ∞)≤⊤))).integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (hs' j) isClosed_Icc))
  calc
    _ = ‖laplaceTest (iteratedDeriv j G) w‖ := by simp [smooth_integral G hG hs,norm_mul]
    _ ≤ ∫ x : ℝ, ‖Complex.exp (w*x)*iteratedDeriv j G x‖ := norm_integral_le_integral_norm _
    _ ≤ _ := by
      rw [←integral_mul_const]
      exact integral_mono_of_nonneg (ae_of_all _ (fun x => norm_nonneg _)) (hJ.norm.mul_const _) (ae_of_all _ hD)

/-- Both signs of the explicit-formula polar displacement. Here ℓ=log T,
α=ℓ/(2π), and w=2πiα(σi-s). -/
theorem explicit_pole_bound (G : ℝ→ℂ) {b : ℝ} (hG : ContDiff ℝ ∞ G)
    (hs : Function.support G⊆Icc (-b) b) (hb : 0≤b) {T a s σ : ℝ}
    (hT : 1<T) (ha : 0<a) (hsT : a*T≤s) (hσ : |σ|≤1/2) (j : ℕ) :
    ‖laplaceTest G ((Real.log T:ℂ)*Complex.I*((σ:ℂ)*Complex.I-s))‖ ≤
      (∫ x : ℝ, ‖iteratedDeriv j G x‖)*T^(b/2)/(a*T*Real.log T)^j := by
  let w := (Real.log T:ℂ)*Complex.I*((σ:ℂ)*Complex.I-s)
  have hp : 0<T := by linarith
  have hl := Real.log_pos hT
  have hpS : 0≤s := (mul_pos ha hp).le.trans hsT
  have hre : w.re = -(Real.log T*σ) := by simp [w,Complex.mul_re,Complex.mul_im]
  have him : w.im = -(Real.log T*s) := by simp [w,Complex.mul_re,Complex.mul_im]
  have HF : a*T*Real.log T≤‖w‖ := by
    have H := Complex.abs_im_le_norm w
    rw [him,abs_neg,abs_mul,abs_of_pos hl,abs_of_nonneg hpS] at H
    exact (mul_le_mul_of_nonneg_right hsT hl.le).trans (by simpa [mul_comm] using H)
  have HB : Real.exp (|w.re| * b) ≤ T^(b/2) := by
    rw [hre,abs_neg,abs_mul,abs_of_pos hl,Real.rpow_def_of_pos hp]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ hl.le) hb]
  apply (le_div_iff₀ (pow_pos (by positivity : 0<a*T*Real.log T) _)).mpr
  have H := laplaceTest_bound G hG hs w j
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) HF j) (norm_nonneg _)).trans
    (by rw [mul_comm ‖laplaceTest G w‖];exact H.trans (mul_le_mul_of_nonneg_left HB (integral_nonneg (fun _ => norm_nonneg _))))

/-- Evaluation of the inverse Fourier representation at a complex argument.
On the real axis it is exactly the original Schwartz test. -/
def spectralExtension (g : SchwartzMap ℝ ℂ) (z : ℂ) := laplaceTest (𝓕 (g:ℝ→ℂ)) (2*Real.pi*Complex.I*z)

theorem spectralExtension_real (g : SchwartzMap ℝ ℂ) (x : ℝ) : spectralExtension g x = g x := by
  have H := congrFun (g.continuous.fourierInv_fourier_eq g.integrable (SchwartzMap.fourierTransformCLM ℂ g).integrable) x
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at H
  refine Eq.trans ?_ H
  unfold spectralExtension laplaceTest
  congr 1;funext ξ
  simp only [smul_eq_mul]
  congr 2
  push_cast;ring

theorem schwartz_pole_bound (g : SchwartzMap ℝ ℂ) {b : ℝ}
    (hs : Function.support (𝓕 (g:ℝ→ℂ))⊆Icc (-b) b) (hb : 0≤b) {T a s σ : ℝ}
    (hT : 1<T) (ha : 0<a) (hsT : a*T≤s) (hσ : |σ|≤1/2) (j : ℕ) :
    ‖spectralExtension g ((Real.log T/(2*Real.pi):ℝ)*((σ:ℂ)*Complex.I-s))‖ ≤
      (∫ x : ℝ, ‖iteratedDeriv j (𝓕 (g:ℝ→ℂ)) x‖)*T^(b/2)/(a*T*Real.log T)^j := by
  have he : (2*Real.pi*Complex.I)*(((Real.log T/(2*Real.pi):ℝ):ℂ)*((σ:ℂ)*Complex.I-s)) =
      (Real.log T:ℂ)*Complex.I*((σ:ℂ)*Complex.I-s) := by
    push_cast;field_simp [Real.pi_ne_zero] <;> ring
  rw [spectralExtension,he]
  exact explicit_pole_bound _ (SchwartzMap.fourierTransformCLM ℂ g).smooth' hs hb hT ha hsT hσ j

#print axioms spectralExtension_real
#print axioms schwartz_pole_bound
#print axioms explicit_pole_bound
#print axioms laplaceTest_bound
end Work2.Arithmetic
