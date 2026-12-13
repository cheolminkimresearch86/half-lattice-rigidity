module

public import Work2.W9DigammaBounds
public import Work2.W9Archimedean
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
/-! Passing the uniform finite-product estimate to Mathlib's actual gamma
function. Uniform first-difference bounds survive pointwise Euler convergence. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace Work2.Arithmetic

private def eulerLog (N : ℕ) (x y : ℝ) := x*Real.log N+Real.log (N.factorial:ℝ)-
  ∑ m ∈ Finset.range (N+1),logRadius (x+m) y

private theorem gammaSeq_log {x : ℝ} (hx : 0<x) (y : ℝ) {N : ℕ} (hN : 0<N) :
    Real.log ‖Complex.GammaSeq (gammaPoint x y) N‖ = eulerLog N x y := by
  have hp : 0<(N:ℝ) := by exact_mod_cast hN
  have hn (m:ℕ) : gammaPoint x y+(m:ℂ) ≠ 0 := by
    intro he;have H := congrArg Complex.re he;simp [gammaPoint] at H;linarith
  have en (m:ℕ) : gammaPoint x y+(m:ℂ) = gammaPoint (x+m) y := by unfold gammaPoint;push_cast;ring
  rw [Complex.GammaSeq,norm_div,norm_mul,norm_prod,←Complex.ofReal_natCast (n:=N),
    Complex.norm_cpow_eq_rpow_re_of_pos hp,Complex.norm_natCast]
  rw [show (gammaPoint x y).re=x by simp [gammaPoint]]
  rw [Real.log_div (by positivity) (Finset.prod_ne_zero_iff.mpr (fun m _ => norm_ne_zero_iff.mpr (hn m))),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow hp,Real.log_prod (fun m _ => norm_ne_zero_iff.mpr (hn m))]
  unfold eulerLog logRadius
  simp_rw [←en]

private theorem euler_deriv {x : ℝ} (hx : 0<x) (y : ℝ) (N : ℕ) :
    HasDerivAt (fun u => eulerLog N u y) (Real.log N-∑ m ∈ Finset.range (N+1),radialRecip (x+m) y) x := by
  have HH (m : ℕ) : HasDerivAt (fun u:ℝ => logRadius (u+m) y) (radialRecip (x+m) y) x := by
    simpa [Function.comp_def] using (radius_derivative (show 0<x+m by positivity) y).comp x ((hasDerivAt_id x).add_const (m:ℝ))
  simpa [eulerLog,Pi.sub_def] using (((hasDerivAt_id x).mul_const (Real.log N)).add_const (Real.log (N.factorial:ℝ))).sub
    (HasDerivAt.fun_sum fun m (_ : m∈Finset.range (N+1)) => HH m)

def actualDigamma (z : ℂ) : ℂ := deriv Complex.Gamma z/Complex.Gamma z

theorem actual_digamma_bound (y : ℝ) :
    |(actualDigamma (gammaPoint (1/4) y)).re-Real.log (2+|y|)| ≤ 30 := by
  let x₀ := (1/4:ℝ)
  let A := Real.log (2+|y|)
  let f := fun x:ℝ => Real.log ‖Complex.Gamma (gammaPoint x y)‖-x*A
  let fN := fun N x => eulerLog N x y-x*A
  have conv {x : ℝ} (hx : 0<x) : Tendsto (fun N : ℕ => fN N x) atTop (𝓝 (f x)) := by
    have H := (Complex.GammaSeq_tendsto_Gamma (gammaPoint x y)).norm.log
      (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa [gammaPoint] using hx)))
    apply (H.sub_const (x*A)).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp [fN,gammaSeq_log hx y hn]
  have hZ : 0<(gammaPoint x₀ y).re := by norm_num [gammaPoint,x₀]
  have hG := Complex.differentiableAt_Gamma (gammaPoint x₀ y) (by
    intro m he;rw [he] at hZ;simp at hZ;linarith)
  have hd : HasDerivAt (fun u : ℝ => Complex.Gamma (gammaPoint u y)) (deriv Complex.Gamma (gammaPoint x₀ y)) x₀ := by
    have HH := (hG.hasDerivAt.comp (x₀:ℂ) ((hasDerivAt_id (x₀:ℂ)).add_const ((y:ℂ)*Complex.I))).comp_ofReal
    simpa [gammaPoint,Function.comp_def] using HH
  have hf : HasDerivAt f ((actualDigamma (gammaPoint x₀ y)).re-A) x₀ := by
    simpa [f,actualDigamma,Pi.sub_def] using (hasDerivAt_logRadius_of_complex hd (Complex.Gamma_ne_zero_of_re_pos hZ)).sub ((hasDerivAt_id x₀).mul_const A)
  apply hf.le_of_lip' (by norm_num)
  have hmem : Icc (1/8:ℝ) 1 ∈ 𝓝 x₀ := Icc_mem_nhds (by norm_num [x₀]) (by norm_num [x₀])
  filter_upwards [hmem] with x hx
  have h0 : x₀∈Icc (1/8:ℝ) 1 := by norm_num [x₀]
  apply le_of_tendsto ((conv (by linarith [hx.1])).sub (conv (by norm_num [x₀] : 0<x₀))).norm
  filter_upwards [eventually_ge_atTop (max 1 ⌈|y|⌉₊)] with N hN
  apply (convex_Icc (1/8:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f:=fN N) (f':=fun a => Real.log N-(∑ m ∈ Finset.range (N+1),radialRecip (a+m) y)-A) (x:=x₀) (y:=x) _ _ h0 hx
  · intro a ha
    simpa [fN,Pi.sub_def] using ((euler_deriv (by linarith [ha.1] : 0<a) y N).sub ((hasDerivAt_id a).mul_const A)).hasDerivWithinAt
  · intro a ha
    simpa [fN,A] using finite_digamma_bound (y:=y) ha.1 ha.2 ((le_max_left _ _).trans hN)
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈|y|⌉₊).trans hN))

/-- The archimedean factor of the logarithmic explicit formula. -/
def gammaOmega (u : ℝ) := (actualDigamma (gammaPoint (1/4) (u/2))).re-Real.log Real.pi

theorem gammaOmega_continuous : Continuous gammaOmega := by
  let V := {z : ℂ | 0<z.re}
  have op : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hol : DifferentiableOn ℂ Complex.Gamma V := by
    intro z hz
    apply (Complex.differentiableAt_Gamma z _).differentiableWithinAt
    intro m hm;change 0<z.re at hz;rw [hm] at hz;simp at hz;linarith
  have hψ (z : ℂ) (hz : z∈V) : ContinuousAt actualDigamma z := by
    have H := hol.analyticOnNhd op z hz
    exact H.deriv.continuousAt.div H.continuousAt (Complex.Gamma_ne_zero_of_re_pos hz)
  apply continuous_iff_continuousAt.mpr
  intro u
  have hp : gammaPoint (1/4) (u/2)∈V := by change 0<(_ : ℂ).re;norm_num [gammaPoint]
  have c : Continuous (fun v : ℝ => gammaPoint (1/4) (v/2)) := by unfold gammaPoint;fun_prop
  have H : ContinuousAt (actualDigamma ∘ (fun v : ℝ => gammaPoint (1/4) (v/2))) u :=
    ContinuousAt.comp (f:=fun v : ℝ => gammaPoint (1/4) (v/2)) (x:=u) (hψ _ hp) c.continuousAt
  exact (Complex.continuous_re.continuousAt.comp H).sub continuousAt_const

theorem gammaOmega_log_error (u : ℝ) : |gammaOmega u-Real.log (2+|u|)|≤36 := by
  have H := actual_digamma_bound (u/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at H
  have A : 0<2+|u|/2 := by positivity
  have B : 0<2+|u| := by positivity
  have hlog : 0≤Real.log (2+|u|)-Real.log (2+|u|/2) := sub_nonneg.mpr (Real.log_le_log A (by linarith [abs_nonneg u]))
  have hlog' : Real.log (2+|u|)-Real.log (2+|u|/2)≤2 := by
    rw [←Real.log_div B.ne' A.ne']
    have Q : (2+|u|)/(2+|u|/2)≤2 := by apply (div_le_iff₀ A).mpr;linarith
    linarith [Real.log_le_sub_one_of_pos (div_pos B A)]
  have pi0 := Real.log_nonneg (by linarith [Real.pi_gt_three] : 1≤Real.pi)
  have pi4 := (Real.log_le_sub_one_of_pos Real.pi_pos).trans (by linarith [Real.pi_lt_four] : Real.pi-1≤4)
  unfold gammaOmega
  rw [abs_le] at H ⊢
  constructor <;> linarith [H.1,H.2]

theorem gammaOmega_convolution (g : SchwartzMap ℝ ℂ) {T a b s α : ℝ}
    (hT : 1<T) (ha : 0<a) (hα : 1≤α) (hs : a*T≤s) (hs' : s≤b*T) :
    ‖archimedeanTerm g gammaOmega T s α-∫ x : ℝ,g x‖ ≤
      ((38+b+1/a)*(∫ x : ℝ, (1+|x|)*‖g x‖))/Real.log T := by
  exact_mod_cast archimedean_comparison g gammaOmega gammaOmega_continuous.measurable
    (show (0:ℝ)≤36 by norm_num) gammaOmega_log_error hT ha hα hs hs'

#print axioms gammaOmega_log_error
#print axioms gammaOmega_convolution
#print axioms actual_digamma_bound
end Work2.Arithmetic
