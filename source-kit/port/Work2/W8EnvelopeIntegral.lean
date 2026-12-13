module

public import Work2.W8CutoffEnvelope
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! Exact Lebesgue mass of the three-piece majorant in Appendix A. -/
open MeasureTheory Set
namespace Work2.Cutoffs

theorem envelope_eq_one {γ x : ℝ} (hp : 0<γ) (hγ : γ≤1) (hx : 0 < x) (hu : x≤1) :
    envelope γ x=1 := by
  have h₁ : 1 ≤ x⁻¹ := (one_le_inv₀ hx).2 hu
  have hprod : γ*x ≤ 1 := (mul_le_of_le_one_left hx.le hγ).trans hu
  have h₂ : 1 ≤ ((γ*x)^2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ (by positivity) hprod)
  simp [envelope,hx.ne',abs_of_pos hx,abs_of_pos (mul_pos hp hx),min_eq_left h₁,min_eq_left h₂]

theorem envelope_eq_inv {γ x : ℝ} (hp : 0<γ) (hx : 1≤x) (hu : x≤γ⁻¹) :
    envelope γ x=x⁻¹ := by
  have hxp : 0<x := lt_of_lt_of_le zero_lt_one hx
  have h₁ : x⁻¹≤1 := (inv_le_one₀ hxp).2 hx
  have hprod : γ*x≤1 := by simpa [hp.ne'] using! mul_le_mul_of_nonneg_left hu hp.le
  have h₂ : 1 ≤ ((γ*x)^2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ (by positivity) hprod)
  simp [envelope,hxp.ne',abs_of_pos hxp,abs_of_pos (mul_pos hp hxp),min_eq_right h₁,min_eq_left h₂]

theorem envelope_eq_tail {γ x : ℝ} (hp : 0<γ) (hγ : γ≤1) (hx : γ⁻¹≤x) :
    envelope γ x=(γ^2)⁻¹*x^(-3:ℝ) := by
  have hx1 : 1≤x := ((one_le_inv₀ hp).2 hγ).trans hx
  have hxp : 0<x := lt_of_lt_of_le zero_lt_one hx1
  have h₁ : x⁻¹≤1 := (inv_le_one₀ hxp).2 hx1
  have hprod : 1≤γ*x := by simpa [hp.ne'] using! mul_le_mul_of_nonneg_left hx hp.le
  have h₂ : ((γ*x)^2)⁻¹≤1 := (inv_le_one₀ (by positivity)).2 (one_le_pow₀ hprod)
  rw [envelope,if_neg hxp.ne',abs_of_pos hxp,abs_of_pos (mul_pos hp hxp),min_eq_right h₁,min_eq_right h₂,
    Real.rpow_neg hxp.le,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  norm_num
  field_simp <;> ring

theorem envelope_integral {γ : ℝ} (hp : 0<γ) (hu : γ<1) :
    (∫ x, envelope γ x)=3+2*Real.log (1/γ) := by
  let T := γ⁻¹
  have hT : 1<T := (one_lt_inv₀ hp).2 hu
  have hTp : 0<T := lt_trans zero_lt_one hT
  have hA : (∫ x in Ioc (0:ℝ) 1, envelope γ x)=1 := by
    calc
      _ = ∫ _ in Ioc (0:ℝ) 1, (1:ℝ) := setIntegral_congr_fun measurableSet_Ioc (fun x hx => envelope_eq_one hp hu.le hx.1 hx.2)
      _ = _ := by norm_num [setIntegral_const,measureReal_def,Real.volume_Ioc]
  have hB : (∫ x in Ioc (1:ℝ) T, envelope γ x) = Real.log T := by
    calc
      _ = ∫ x in Ioc (1:ℝ) T, x⁻¹ := setIntegral_congr_fun measurableSet_Ioc (fun x hx => envelope_eq_inv hp hx.1.le hx.2)
      _ = ∫ x in (1:ℝ)..T, x⁻¹ := (intervalIntegral.integral_of_le hT.le).symm
      _ = _ := by rw [integral_inv_of_pos zero_lt_one hTp,div_one]
  have hC : (∫ x in Ioi T, envelope γ x) = 1/2 := by
    calc
      _ = ∫ x in Ioi T, (γ^2)⁻¹*x^(-3:ℝ) := setIntegral_congr_fun measurableSet_Ioi (fun x hx => envelope_eq_tail hp hu.le (le_of_lt hx))
      _ = _ := by
        rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hTp]
        norm_num [Real.rpow_neg hTp.le,T,hp.ne']
        field_simp
  have iA : IntegrableOn (envelope γ) (Ioc 0 1) := by
    by_contra hn
    rw [integral_undef hn] at hA
    norm_num at hA
  have iB : IntegrableOn (envelope γ) (Ioc 1 T) := by
    by_contra hn
    rw [integral_undef hn] at hB
    linarith [Real.log_pos hT]
  have iC : IntegrableOn (envelope γ) (Ioi T) := by
    by_contra hn
    rw [integral_undef hn] at hC
    norm_num at hC
  have hBC : IntegrableOn (envelope γ) (Ioi 1) := by
    rw [←Ioc_union_Ioi_eq_Ioi hT.le]; exact iB.union iC
  have hsplit : (∫ x in Ioi (0:ℝ), envelope γ x)=1+(Real.log T+1/2) := by
    rw [←Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1),setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi iA hBC,
      ←Ioc_union_Ioi_eq_Ioi hT.le,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi iB iC,hA,hB,hC]
  have he (x : ℝ) : envelope γ |x|=envelope γ x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,envelope_even]
  have h := integral_comp_abs (f:=envelope γ)
  simp only [he,hsplit] at h
  rw [one_div]
  linarith

theorem envelope_integrable {γ : ℝ} (hp : 0<γ) (hu : γ<1) : Integrable (envelope γ) := by
  by_contra hn
  have h := envelope_integral hp hu
  rw [integral_undef hn,one_div] at h
  linarith [Real.log_pos ((one_lt_inv₀ hp).2 hu)]

#print axioms envelope_integral
#print axioms envelope_integrable
end Work2.Cutoffs
