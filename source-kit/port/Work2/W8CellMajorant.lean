module

public import Work2.W8SmallMass
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section
open MeasureTheory Set SchwartzMap
open scoped FourierTransform
namespace Work2.W8
open Cutoffs

def cellMajorant : SchwartzMap ℝ ℂ :=
  (6/5:ℝ) • sincSquareTaper (3/16) (1/1000) (by norm_num) (by norm_num)

def cellWeight (x : ℝ) : ℝ := (6/5)*sineKernel (3*x/8)^2 * chi (x/1000)

@[simp] theorem cellMajorant_apply (x : ℝ) : cellMajorant x = (cellWeight x : ℂ) := by
  simp only [cellMajorant,SchwartzMap.smul_apply, Complex.real_smul, smul_eq_mul,sincSquareTaper_apply,cellWeight,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,show (2:ℝ)*(3/16)*x=3*x/8 by ring,
    show (1/1000:ℝ)*x=x/1000 by ring,mul_assoc]

theorem cellWeight_nonneg (x : ℝ) : 0 ≤ cellWeight x :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (chi_nonneg _)

theorem cellWeight_lower {x : ℝ} (hx : |x| ≤ 1/2) : 1 ≤ cellWeight x := by
  have hp : |Real.pi*(3*x/8)| ≤ 3/5 := by
    rw [abs_mul,abs_of_pos Real.pi_pos,abs_div,abs_mul]
    norm_num
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx), Real.pi_lt_d2]
  have hq := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at hq
  have hS : 47/50 ≤ sineKernel (3*x/8) := by linarith [sinc_taylor_lower (3*x/8)]
  have hc := (abs_le.mp (chi_error (x/1000))).2
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<1000)] at hc
  have hc' : 99/100 ≤ chi (x/1000) := by
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx),Real.pi_lt_four]
  unfold cellWeight
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤47/50) hS 2)
      (by norm_num : (0:ℝ) ≤ 6/5)) hc' (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))
  exact (by norm_num : (1:ℝ) ≤ (6/5)*(47/50)^2*(99/100)).trans h

theorem integrable_cellWeight : Integrable cellWeight := by
  have h : Integrable (fun x => (cellMajorant x).re) := cellMajorant.integrable.re
  simpa using! h

theorem cellWeight_integral_le : (∫ x, cellWeight x) ≤ 16/5 := by
  have hscaled : Integrable (fun x : ℝ => sineKernel (x/(8/3))^2) :=
    integrable_sineKernel_sq.comp_div (by norm_num)
  have e (x : ℝ) : 3*x/8 = x/(8/3) := by ring
  have hb : (∫ x, cellWeight x) ≤ ∫ x : ℝ, (6/5)*sineKernel (x/(8/3))^2 :=
    integral_mono integrable_cellWeight (hscaled.const_mul _) fun x => by
      unfold cellWeight
      rw [e]
      exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (sq_nonneg _)) (chi_le_one _)
  rw [integral_const_mul,Measure.integral_comp_div (fun x : ℝ => sineKernel x ^ 2) (8/3),integral_sineKernel_sq] at hb
  norm_num at hb ⊢
  simpa only [abs_of_pos (by norm_num : (0:ℝ)<8/3),show (6/5:ℝ)*(8/3)=16/5 by norm_num] using! hb

theorem cellMajorant_band :
    tsupport (𝓕 (cellMajorant : ℝ → ℂ)) ⊆ Icc (-(47/125):ℝ) (47/125) := by
  have H := sincSquareTaper_band (3/16) (1/1000) (by norm_num) (by norm_num)
  have H' : tsupport (𝓕 ((sincSquareTaper (3/16) (1/1000) (by norm_num) (by norm_num)) : ℝ → ℂ)) ⊆
      Icc (-(47/125):ℝ) (47/125) := by convert! H using 2 <;> norm_num
  apply closure_minimal _ isClosed_Icc
  intro ξ hξ
  by_contra h
  apply hξ
  have hf := image_eq_zero_of_notMem_tsupport (fun hh => h (H' hh))
  change fourierTransformCLM ℝ cellMajorant ξ = 0
  rw [cellMajorant,map_smul]
  change (6/5:ℝ) • ((fourierTransformCLM ℝ (sincSquareTaper (3/16) (1/1000) (by norm_num) (by norm_num))) ξ) = 0
  rw [show (fourierTransformCLM ℝ (sincSquareTaper (3/16) (1/1000) (by norm_num) (by norm_num))) ξ = 0 from hf,smul_zero]

#print axioms cellWeight_lower
#print axioms cellMajorant_band
#print axioms cellWeight_integral_le
end Work2.W8
