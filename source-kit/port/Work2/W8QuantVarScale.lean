module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

/-! Numerical scale of the reference variance in Appendix A. -/
namespace Work2.W8

theorem log_envelope_scale (x : ℝ) (hx : 0 ≤ x) :
    (3+2*x)^2 * Real.exp (-x/8) ≤ 200 := by
  let y := (3+2*x)/32
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have he : y ≤ Real.exp (y-1) := by linarith [Real.add_one_le_exp (y-1)]
  have hs := pow_le_pow_left₀ hy he 2
  have heq : (Real.exp (y-1))^2 = Real.exp (2*y-2) := by
    rw [←Real.exp_nat_mul];congr 1; push_cast; ring
  rw [heq] at hs
  have H : (3+2*x)^2 * Real.exp (-x/8) ≤ 1024 * Real.exp (-(29/16)) := by
    calc
      _ = 1024 * (y^2*Real.exp (-x/8)) := by dsimp [y]; ring
      _ ≤ 1024 * (Real.exp (2*y-2)*Real.exp (-x/8)) := by gcongr
      _ = _ := by rw [←Real.exp_add]; congr 2; dsimp [y]; ring
  apply H.trans
  rw [Real.exp_neg, ←div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h : (1+29/256:ℝ) ≤ Real.exp (29/256) := by linarith [Real.add_one_le_exp (29/256)]
  have h16 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1+29/256) h 16
  rw [←Real.exp_nat_mul] at h16
  norm_num1 at h16
  linarith

theorem variance_scale {t L : ℝ} (ht : 0<t) (ht' : t≤1) (hL : L=10^4*t^(-(9/8:ℝ))) :
    16/L*(24*(3+2*Real.log (1/t))^2+2) ≤ 7.6832*t := by
  let x := Real.log (1/t)
  have hx : 0 ≤ x := Real.log_nonneg ((one_le_div ht).2 ht')
  have hh := log_envelope_scale x hx
  have he : t^(1/8:ℝ)=Real.exp (-x/8) := by
    rw [Real.rpow_def_of_pos ht];dsimp [x];simp only [one_div,Real.log_inv,neg_neg]; congr 1 <;> ring
  rw [←he] at hh
  have hl : t^(1/8:ℝ) ≤ 1 := Real.rpow_le_one ht.le ht' (by norm_num)
  have hpos := Real.rpow_pos_of_pos ht (1/8:ℝ)
  have H : 16/L = (16/10000:ℝ)*t*t^(1/8:ℝ) := by
    rw [hL,Real.rpow_neg ht.le,show (9/8:ℝ) = 1+1/8 by norm_num,Real.rpow_add ht,Real.rpow_one]
    field_simp
    ring
  rw [H]
  change 16/10000*t*t^(1/8:ℝ)*(24*(3+2*x)^2+2) ≤ _
  calc
    _ = t*(16/10000*(24*((3+2*x)^2*t^(1/8:ℝ))+2*t^(1/8:ℝ))) := by ring
    _ ≤ t*(16/10000*(24*200+2*1)) := by gcongr
    _ = _ := by ring

#print axioms log_envelope_scale
#print axioms variance_scale
end Work2.W8
