module

public import Work2.W8WindowBand
public import Work2.W8SmallMass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! The quartic sinc integral and its lower bound on the half unit interval. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Work2.Cutoffs

theorem sinc_sq_lower_half {x : ℝ} (hx : |x|≤1/2) : (2/Real.pi)^2 ≤ sineKernel x^2 := by
  have h (u : ℝ) (hu : 0≤u) (ht : u≤1/2) : 2/Real.pi ≤ sineKernel u := by
    rcases hu.eq_or_lt with rfl|hp
    · rw [sineKernel_zero,div_le_one Real.pi_pos];exact Real.two_le_pi
    · rw [sineKernel_of_ne_zero hp.ne',le_div_iff₀ (mul_pos Real.pi_pos hp)]
      exact Real.mul_le_sin (mul_nonneg Real.pi_pos.le hu) (by nlinarith [mul_le_mul_of_nonneg_left ht Real.pi_pos.le])
  have hh := h |x| (abs_nonneg _) hx
  have he : sineKernel |x|=sineKernel x := by rcases le_total 0 x with hi|hi <;> simp [abs_of_nonneg,abs_of_nonpos,hi]
  rw [he] at hh
  exact pow_le_pow_left₀ (by positivity) hh 2

theorem triangle_square_integral : (∫ x, (W8.overlap 1 x)^2) = 2/3 := by
  let f (x : ℝ) := W8.overlap 1 x ^ 2
  have h := integral_comp_abs (f:=f)
  have he (x : ℝ) : f |x|=f x := by simp [f,W8.overlap]
  simp only [he] at h
  have zeroTail : (∫ x in Ioi (1:ℝ), f x) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hx' : 1<x := hx
    simp [f,W8.overlap,abs_of_pos (by linarith : 0<x),max_eq_right (by linarith : 1-x≤0)]
  have hi : Integrable f := (by unfold f W8.overlap;fun_prop : Continuous f).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (K:=Icc (-1:ℝ) 1) isCompact_Icc (fun x hx => by
      have hh : 1 < |x| := lt_of_not_ge (fun hu => hx (abs_le.mp hu))
      simp [f,W8.overlap,max_eq_right (by linarith : 1-|x|≤0)]))
  have hc : (∫ x in Ioc (0:ℝ) 1, f x) = 1/3 := by
    calc
      _ = ∫ x in Ioc (0:ℝ) 1, 1-2*x+x^2 := setIntegral_congr_fun measurableSet_Ioc (fun x hx => by
        simp [f,W8.overlap,abs_of_nonneg hx.1.le,max_eq_left (sub_nonneg.mpr hx.2)];ring)
      _ = _ := by
        rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),intervalIntegral.integral_add
          ((by fun_prop : Continuous (fun x : ℝ => 1-2*x)).intervalIntegrable _ _) ((by fun_prop : Continuous (fun x : ℝ => x^2)).intervalIntegrable _ _),
          intervalIntegral.integral_sub intervalIntegrable_const ((by fun_prop : Continuous (fun x : ℝ => 2*x)).intervalIntegrable _ _),
          intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow,integral_id]
        norm_num
  rw [←Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ)≤1),setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn hi.integrableOn,
    hc,zeroTail,add_zero] at h
  exact h.trans (by norm_num)

theorem sinc_fourth_integral : (∫ x : ℝ, sineKernel x^4)=2/3 := by
  let g := W8.overlap 1
  have hc : Continuous g := by unfold g W8.overlap;fun_prop
  have he (x : ℝ) : W8.inverseWeight g x = ((sineKernel x)^2:ℝ) := by simpa only [Complex.ofReal_pow] using! W8.sine_square_inverse_triangle x
  have hi : Integrable (W8.inverseWeight g) := (funext he).symm ▸ W8.integrable_sineKernel_sq.ofReal
  have h := W8.sine_square_pairing hc W8.integrable_overlap_one hi
  have he₂ (x : ℝ) : W8.inverseWeight g x*(sineKernel x:ℂ)^2=((sineKernel x^4:ℝ):ℂ) := by rw [he];push_cast;ring
  have he₃ (x : ℝ) : W8.overlap 1 x*g x=(W8.overlap 1 x)^2 := (sq _).symm
  simp_rw [he₂,he₃,integral_complex_ofReal,triangle_square_integral] at h
  exact_mod_cast h

theorem sinc_reference_integral : (∫ x : ℝ, sineKernel x^2*(1-sineKernel x^2))=1/3 := by
  have hI : Integrable (fun x : ℝ => sineKernel x^4) := by
    by_contra h;have hq := sinc_fourth_integral;rw [integral_undef h] at hq;norm_num at hq
  have he (x : ℝ) : sineKernel x^2*(1-sineKernel x^2)=sineKernel x^2-sineKernel x^4 := by ring
  simp_rw [he,integral_sub W8.integrable_sineKernel_sq hI,W8.integral_sineKernel_sq,sinc_fourth_integral]
  norm_num

#print axioms sinc_fourth_integral
#print axioms sinc_sq_lower_half
end Work2.Cutoffs
