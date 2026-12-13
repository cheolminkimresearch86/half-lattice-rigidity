module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! Effective estimates on the real logarithmic derivative of Euler's Gamma
product. A comparison on each unit interval telescopes with error ≤ 1/x. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace Work2.Arithmetic

def gammaPoint (x y : ℝ) : ℂ := x+y*Complex.I
def logRadius (x y : ℝ) := Real.log ‖gammaPoint x y‖
def radialRecip (x y : ℝ) := ((gammaPoint x y)⁻¹).re

private theorem x_le_radius (x y : ℝ) : x≤‖gammaPoint x y‖ := by
  simpa [gammaPoint] using Complex.re_le_norm (gammaPoint x y)

private theorem y_le_radius (x y : ℝ) : |y|≤‖gammaPoint x y‖ := by
  simpa [gammaPoint] using Complex.abs_im_le_norm (gammaPoint x y)

theorem hasDerivAt_logRadius_of_complex {f : ℝ→ℂ} {v : ℂ} {x : ℝ} (h : HasDerivAt f v x)
    (hz : f x ≠0) : HasDerivAt (fun t => Real.log ‖f t‖) (v/f x).re x := by
  have H := (h.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).div_const 2
  convert H using 1
  · funext t;rw [Real.log_pow];ring
  · rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply,Complex.div_re,Complex.sq_norm]
    simp [Complex.mul_re];ring

theorem radius_derivative {x : ℝ} (hx : 0<x) (y : ℝ) :
    HasDerivAt (fun u => logRadius u y) (radialRecip x y) x := by
  have H : HasDerivAt (fun t => gammaPoint t y) 1 x := by
    simpa [gammaPoint] using (Complex.ofRealCLM.hasDerivAt (x:=x)).add_const ((y:ℂ)*Complex.I)
  simpa [logRadius,radialRecip] using hasDerivAt_logRadius_of_complex H
    (norm_pos_iff.mp (hx.trans_le (x_le_radius _ _)))

private theorem recip_delta {a b : ℝ} (ha : 0<a) (hab : a≤b) (y : ℝ) :
    |radialRecip a y-radialRecip b y| ≤ a⁻¹-b⁻¹ := by
  have hb := ha.trans_le hab
  have ha' := norm_pos_iff.mp (ha.trans_le (x_le_radius _ y))
  have hb' := norm_pos_iff.mp (hb.trans_le (x_le_radius _ y))
  have e : (gammaPoint a y)⁻¹-(gammaPoint b y)⁻¹ = (b-a : ℝ)/(gammaPoint a y*gammaPoint b y) := by
    field_simp [ha',hb'];push_cast;unfold gammaPoint;ring
  calc
    _ ≤ ‖(gammaPoint a y)⁻¹-(gammaPoint b y)⁻¹‖ := Complex.abs_re_le_norm _
    _ = (b-a)/(‖gammaPoint a y‖*‖gammaPoint b y‖) := by rw [e,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hab)]
    _ ≤ (b-a)/(a*b) := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (mul_pos ha hb) (mul_le_mul (x_le_radius _ _) (x_le_radius _ _) hb.le (norm_nonneg _))
    _ = _ := by field_simp <;> ring

theorem logRadius_step {x : ℝ} (hx : 0<x) (y : ℝ) :
    |logRadius (x+1) y-logRadius x y-radialRecip x y|≤ x⁻¹-(x+1)⁻¹ := by
  have hd (u : ℝ) (hu : u∈Icc x (x+1)) := radius_derivative (hx.trans_le hu.1) y
  obtain ⟨c,hc,H⟩ := exists_hasDerivAt_eq_slope _ _ (by linarith : x<x+1)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt) (fun u hu => hd u (Ioo_subset_Icc_self hu))
  rw [add_sub_cancel_left,div_one] at H
  rw [←H,abs_sub_comm]
  exact (recip_delta hx hc.1.le y).trans (sub_le_sub_left (inv_anti₀ (hx.trans hc.1) hc.2.le) _)

theorem euler_recip_sum {x : ℝ} (hx : 0<x) (y : ℝ) (N : ℕ) :
    |(∑ m ∈ Finset.range N, radialRecip (x+m) y)-(logRadius (x+N) y-logRadius x y)|≤x⁻¹-(x+N)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ,←add_assoc]
    have H := logRadius_step (show 0<x+N by positivity) y
    let A := ∑ m ∈ Finset.range N,radialRecip (x+m) y
    change |A+radialRecip (x+N) y-(logRadius (x+N+1) y-logRadius x y)| ≤ _
    have E : A+radialRecip (x+N) y-(logRadius (x+N+1) y-logRadius x y) =
      (A-(logRadius (x+N) y-logRadius x y))-(logRadius (x+N+1) y-logRadius (x+N) y-radialRecip (x+N) y) := by ring
    rw [E]
    exact (abs_sub _ _).trans (by dsimp only [A];linarith)

theorem finite_digamma_bound {x y : ℝ} {N : ℕ} (hx : 1/8≤x) (hx' : x≤1) (hn : 1≤N) (hy : |y|≤N) :
    |(Real.log N-∑ m ∈ Finset.range (N+1),radialRecip (x+m) y)-Real.log (2+|y|)| ≤ 30 := by
  have hxp : 0<x := by linarith
  have hn' : (1:ℝ)≤N := by exact_mod_cast hn
  have hnp : 0<(N:ℝ) := by linarith
  have he := euler_recip_sum hxp y (N+1)
  have hup (a : ℝ) (ha : 0≤a) : ‖gammaPoint a y‖≤a+|y| := by
    simpa [gammaPoint,norm_mul,Real.norm_of_nonneg ha] using norm_add_le (a:ℂ) ((y:ℂ)*Complex.I)
  have lN : |Real.log N-logRadius (x+(N+1:ℕ)) y| ≤ 4 := by
    have p := x_le_radius (x+(N+1:ℕ)) y
    have q := hup (x+(N+1:ℕ)) (by positivity)
    have u : (N:ℝ)≤‖gammaPoint (x+(N+1:ℕ)) y‖ := by push_cast at *;linarith
    have pp := hnp.trans_le u
    rw [logRadius,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hnp u)),←Real.log_div pp.ne' hnp.ne']
    have q' : ‖gammaPoint (x+(N+1:ℕ)) y‖/(N:ℝ)≤4 := by apply (div_le_iff₀ hnp).mpr;push_cast at *;linarith
    linarith [Real.log_le_sub_one_of_pos (div_pos pp hnp)]
  have ly : |logRadius x y-Real.log (2+|y|)|≤18 := by
    have p := x_le_radius x y
    have q := y_le_radius x y
    have pp := hxp.trans_le p
    have u : ‖gammaPoint x y‖≤2+|y| := (hup x hxp.le).trans (by linarith)
    rw [logRadius,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log pp u)),←Real.log_div (by positivity) pp.ne']
    have q' : (2+|y|)/‖gammaPoint x y‖≤18 := by apply (div_le_iff₀ pp).mpr;linarith
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0<(2+|y|)/‖gammaPoint x y‖)]
  have hl : x⁻¹≤8 := by rw [←one_div,div_le_iff₀ hxp];linarith
  have p : 0 ≤ (x+(N+1:ℕ))⁻¹ := by positivity
  rw [abs_le] at *
  constructor <;> linarith [he.1,he.2,lN.1,lN.2,ly.1,ly.2]

#print axioms finite_digamma_bound
end Work2.Arithmetic
