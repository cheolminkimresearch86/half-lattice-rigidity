module

public import Work2.W8BumpDerivatives
public import Work2.W8Taper
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! Closed, executable coefficients for every physical decay order of the
cutoff chi. Both differentiation under Fourier inversion and integration by
parts use the compact frequency density of the normalized manuscript bump. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology FourierTransform ContDiff
namespace Work2.Cutoffs

private theorem inverse_even {g : ℝ → ℝ} (hg : ∀ t,g (-t)=g t) : inverse g=𝓕 (fun t => (g t:ℂ)) := by
  funext x
  rw [inverse_eq_fourierInv,Real.fourierInv_eq_fourier_comp_neg]
  simp only [hg]

private theorem support_jet {f : ℝ→ℂ} {J : Set ℝ} (hJ : IsClosed J) (hf : Function.support f⊆J) (n : ℕ) :
    Function.support (iteratedDeriv n f)⊆J := by
  induction n with
  | zero => simpa using! hf
  | succ n ih => rw [iteratedDeriv_succ];exact support_deriv_subset.trans (closure_minimal ih hJ)

private theorem complex_jet {g : ℝ→ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    iteratedDeriv n (fun t => (g t:ℂ)) = fun t => ((iteratedDeriv n g t:ℝ):ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext x
    exact ((hg.differentiable_iteratedDeriv n (by exact_mod_cast (ENat.coe_lt_top n)) x).hasDerivAt.ofReal_comp).deriv

theorem base_inverse_weighted (n : ℕ) (x : ℝ) :
    (2*Real.pi*|x|)^n * ‖inverse baseKernel.density x‖ ≤ (18*bumpDerivativeBound n:ℕ) := by
  let f := fun t => (baseKernel.density t:ℂ)
  let J := Icc (-(1/2):ℝ) (1/2)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp baseKernel_smooth
  have hs : Function.support f⊆J := by
    intro t ht
    exact baseKernel.support (fun he => ht (by simp [f,he]))
  have hsupport (k : ℕ) := support_jet (show IsClosed J from isClosed_Icc) hs k
  have hI (k : ℕ) : Integrable (iteratedDeriv k f) :=
    (hf.continuous_iteratedDeriv k (by exact_mod_cast (le_top : (k:ℕ∞)≤⊤))).integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (hsupport k) isClosed_Icc))
  have hF := congrFun (Real.fourier_iteratedDeriv (N:=⊤) (n:=n) hf (fun k _ => hI k) le_top) x
  have hb : (∫ t, ‖iteratedDeriv n f t‖)≤(18*bumpDerivativeBound n:ℕ) := by
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=J) (fun t ht => by simp [show iteratedDeriv n f t=0 from not_ne_iff.mp (fun he => ht (hsupport n he))])]
    have hle := setIntegral_mono_on (μ:=volume) (s:=J) (g:=fun _ : ℝ => ((18*bumpDerivativeBound n:ℕ):ℝ)) (hI n).norm.integrableOn
      (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc (fun t _ => by
        change ‖iteratedDeriv n (fun y => (baseKernel.density y:ℂ)) t‖≤((18*bumpDerivativeBound n:ℕ):ℝ)
        rw [complex_jet baseKernel_smooth,Complex.norm_real,Real.norm_eq_abs]
        exact baseKernel_derivative_bound n t)
    have hJ : volume.real J=1 := by norm_num [J,measureReal_def,Real.volume_Icc]
    simpa [setIntegral_const,hJ] using! hle
  have hnorm : ‖𝓕 (iteratedDeriv n f) x‖ ≤ (18*bumpDerivativeBound n:ℕ) :=
    (Real.norm_fourier_le_integral_norm _ _).trans hb
  change ‖𝓕 (iteratedDeriv n f) x‖ ≤ _ at hnorm
  rw [hF] at hnorm
  simpa only [inverse_even baseKernel.even,norm_smul,norm_pow,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le,Complex.norm_I,mul_one,f] using hnorm

/-- Executable integer bound on (1+|x|)^n |chi(x)|. -/
def chiDecayBound (n : ℕ) : ℕ := 2^n*(1+18*bumpDerivativeBound n)

theorem chi_weighted_bound (n : ℕ) (x : ℝ) : (1+|x|)^n*chi x ≤ (chiDecayBound n:ℝ) := by
  have hc := chi_le_one x
  have hc₀ := chi_nonneg x
  by_cases hx : |x|≤1
  · have hp := pow_le_pow_left₀ (show 0≤1+|x| by positivity) (show 1+|x|≤2 by linarith) n
    apply (mul_le_of_le_one_right (by positivity) hc).trans (hp.trans ?_)
    simp only [chiDecayBound,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
    nlinarith [mul_nonneg (by positivity : (0:ℝ)≤2^n) (by positivity : (0:ℝ)≤18*(bumpDerivativeBound n:ℝ))]
  · have hp := pow_le_pow_left₀ (show 0≤1+|x| by positivity) (show 1+|x|≤2*|x| by linarith) n
    have hb := base_inverse_weighted n x
    have h2 : |x|≤2*Real.pi*|x| := by nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg x)]
    have hχ : chi x ≤ ‖inverse baseKernel.density x‖ := by
      unfold chi;nlinarith [mul_le_of_le_one_right (norm_nonneg (inverse baseKernel.density x)) (norm_inverse_kernel_le_one baseKernel x)]
    have hw := (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h2 n) hχ hc₀ (by positivity)).trans hb
    rw [mul_pow] at hp
    calc (1+|x|)^n*chi x ≤ (2^n*|x|^n)*chi x := mul_le_mul_of_nonneg_right hp hc₀
         _ = 2^n*(|x|^n*chi x) := mul_assoc _ _ _
         _ ≤ 2^n*((18*bumpDerivativeBound n:ℕ):ℝ) := mul_le_mul_of_nonneg_left hw (by positivity)
         _ ≤ _ := by simp only [chiDecayBound,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat];gcongr;linarith

theorem chi_scaled_decay (n : ℕ) {a : ℝ} (ha : 0<a) (x : ℝ) :
    chi (a*x) ≤ ((chiDecayBound n:ℝ)*(max 1 a⁻¹)^n)/(1+|x|)^n := by
  let M := max 1 a⁻¹
  have hm : 1≤M := le_max_left _ _
  have hm' : 1≤M*a := (inv_le_iff_one_le_mul₀ ha).mp (le_max_right _ _)
  have hx : 1+|x|≤M*(1+|a*x|) := by
    rw [abs_mul,abs_of_pos ha]
    nlinarith [mul_le_mul_of_nonneg_right hm' (abs_nonneg x)]
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show 0≤1+|x| by positivity) hx n) (chi_nonneg (a*x))
  rw [le_div_iff₀ (by positivity),mul_comm (chi (a*x))]
  rw [mul_pow] at hp
  calc _ ≤ (M^n*(1+|a*x|)^n)*chi (a*x) := hp
       _ = M^n*((1+|a*x|)^n*chi (a*x)) := by ring
       _ ≤ M^n*(chiDecayBound n:ℝ) := mul_le_mul_of_nonneg_left (chi_weighted_bound n _) (by positivity)
       _ = _ := mul_comm _ _

/-- The explicit physical derivative bound for any compact positive kernel
with the manuscript normalization. -/
theorem inverse_kernel_derivatives {γ : ℝ} (K : Kernel γ) (hγ : 0≤γ) (hc : Continuous K.density)
    (n : ℕ) (x : ℝ) : ‖iteratedDeriv n (inverse K.density) x‖ ≤ (2*Real.pi*γ)^n := by
  let f (t : ℝ) : ℂ := (K.density t:ℂ)
  have hf : Continuous f := Complex.continuous_ofReal.comp hc
  have hfK : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun t ht => K.support (fun he => ht (by simp [f,he]))) isClosed_Icc)
  have hi (k : ℕ) : Integrable (fun t : ℝ => t^k • f t) :=
    ((continuous_id.pow k).smul hf).integrable_of_hasCompactSupport (hfK.smul_left (f:=fun t : ℝ => t^k))
  have he := congrFun (Real.iteratedDeriv_fourier (f:=f) (N:=⊤) (n:=n) (fun k _ => hi k) le_top) x
  rw [inverse_even K.even]
  change ‖iteratedDeriv n (𝓕 f) x‖ ≤ _
  rw [he]
  apply (Real.norm_fourier_le_integral_norm _ _).trans
  let w (t : ℝ) := ((-2*(Real.pi:ℂ)*Complex.I*(t:ℂ))^n) • f t
  have hwi : Integrable w := (show Continuous w by dsimp [w];fun_prop).integrable_of_hasCompactSupport
    (hfK.smul_left (f:=fun t : ℝ => (-2*(Real.pi:ℂ)*Complex.I*(t:ℂ))^n))
  have hb (t : ℝ) : ‖w t‖ ≤ (2*Real.pi*γ)^n * K.density t := by
    simp only [w,f,norm_smul,norm_pow,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le,abs_of_nonneg (K.nonneg t)]
    by_cases ht : K.density t=0
    · simp [ht]
    have ht' := abs_le.mpr (K.support ht)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht' (by positivity)) n) (K.nonneg t)
  have hh := integral_mono hwi.norm (K.integrable.const_mul ((2*Real.pi*γ)^n)) hb
  rw [integral_const_mul,K.mass,mul_one] at hh
  exact hh

theorem chi_derivative_bound (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (fun t => (chi t:ℂ)) x‖ ≤ (2*Real.pi)^n := by
  have he : (fun t => (chi t:ℂ))=inverse (squareKernel baseKernel).density :=
    funext (fun t => (squareKernel_inverse baseKernel t).symm)
  rw [he]
  have h := inverse_kernel_derivatives (squareKernel baseKernel) (by norm_num)
    (squareKernel_smooth baseKernel baseKernel_smooth).continuous n x
  simpa only [show (1/2:ℝ)+1/2=1 by norm_num,mul_one] using! h

#print axioms chi_derivative_bound
#print axioms base_inverse_weighted
#print axioms chi_scaled_decay
end Work2.Cutoffs
