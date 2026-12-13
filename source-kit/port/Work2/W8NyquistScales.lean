module

public import Work2.QuantitativeTarget

@[expose] public section

/-! Explicit scale arithmetic for the first alignment probability inequality. -/
noncomputable section
open MeasureTheory Set
namespace Work2.Quantitative

theorem Lscale_lower {t : ℝ} (ht : 0<t) (ht' : t≤1) : 10^4/t ≤ Lscale t := by
  have h := Real.rpow_le_rpow_of_exponent_ge ht ht' (show -(9/8:ℝ)≤ -1 by norm_num)
  rw [Real.rpow_neg_one] at h
  simpa only [Lscale,div_eq_mul_inv] using! mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤10^4)

theorem nyquist_tail_scale {t : ℝ} (ht : 0<t) (ht' : t≤1) :
    6≤Rscale t/Lscale t ∧ 2*6^8/(7*(Rscale t/Lscale t)^7) ≤ t/500 := by
  have hp : 0<Lscale t := by unfold Lscale;positivity
  have he : Rscale t/Lscale t=16*t^(-(3/16:ℝ)) := by unfold Rscale;field_simp <;> ring
  rw [he]
  have hh := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht' (by norm_num : -(3/16:ℝ)≤0)
  refine ⟨by linarith,?_⟩
  rw [mul_pow,←Real.rpow_mul_natCast ht.le (-(3/16:ℝ)) 7]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hmul : t*t^(-(3/16:ℝ)*(7:ℕ))=t^(-(5/16:ℝ)) := by
    calc
      _ = t^(1:ℝ)*t^(-(3/16:ℝ)*(7:ℕ)) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add ht];norm_num
  have hh' := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht' (by norm_num : -(5/16:ℝ)≤0)
  nlinarith only [hmul,hh']

theorem density_budget [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω→ℝ} (hi : Integrable N P) (hsi : Integrable (fun ω => (N ω-1)^2) P)
    {L t : ℝ} (ht : 0<t) (hL : 10^4/t≤L)
    (h : (∫ ω,(N ω-1)^2 ∂P)≤(4*L^2)⁻¹+t^2/100) :
    2*(∫ ω,|N ω-1| ∂P)≤t/2 := by
  have ha : Integrable (fun ω => |N ω-1|) P := (hi.sub (integrable_const 1)).abs
  have hab (ω : Ω) : 2*|N ω-1| ≤ t/10+(10/t)*(N ω-1)^2 := by
    have h' := sq_nonneg (|N ω-1|-t/10)
    field_simp [ht.ne'];nlinarith [sq_abs (N ω-1)]
  have H := integral_mono (ha.const_mul 2) ((integrable_const (t/10)).add (hsi.const_mul (10/t))) hab
  change (∫ω,2*|N ω-1| ∂P) ≤ ∫ω,t/10+(10/t)*(N ω-1)^2 ∂P at H
  rw [integral_const_mul,integral_add (g:=fun ω => (10/t)*(N ω-1)^2) (integrable_const (t/10)) (hsi.const_mul _),integral_const,integral_const_mul] at H
  simp [measureReal_def] at H
  have hLp : 0<L := lt_of_lt_of_le (by positivity) hL
  have hlt := (div_le_iff₀ ht).mp hL
  have hS : (4*L^2)⁻¹ ≤ t^2/100 := by
    rw [←one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    have hq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10^4) hlt 2
    nlinarith only [hq]
  have hb := mul_le_mul_of_nonneg_left (h.trans (add_le_add_left hS _)) (by positivity : 0≤10/t)
  have he : (10/t)*(t^2/100+t^2/100)=t/5 := by field_simp <;> ring
  rw [he] at hb
  linarith

theorem upper_probability_arithmetic {p A D M δ t lam V N O : ℝ}
    (ht : 0<t) (ht' : t≤1) (hM : 0<M) (hscale : t^4*M=10^24)
    (hd : 0≤δ) (hd' : δ≤M⁻¹) (hD : D≤2*M⁻¹^2) (hl : |lam-1|≤t/100)
    (hv : V≤(10/9)*(2*A+2*(lam-1)+3*t+t/100+10^5*δ/t+2*D+10^4*(t*M)^(-2:ℤ)))
    (hn : 2*N≤t/2) (ho : O≤lam*(t/500)) (hp : p≤V+2*N+4*Real.pi*δ*lam+4*O) :
    p≤20/9*A+6*t := by
  have hl' : lam≤2 := by linarith [(abs_le.mp hl).2]
  have hmi : M⁻¹=t^4/10^24 := by field_simp [hM.ne'];nlinarith only [hscale]
  have hq : t^4≤t^2 := pow_le_pow_of_le_one ht.le ht' (by decide : 2≤4)
  have hq' : t^2≤t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht')]
  have h8 : t^8≤t := by exact (pow_le_pow_of_le_one ht.le ht' (by decide : 1≤8)).trans_eq (pow_one _)
  have h6 : t^6≤t := by exact (pow_le_pow_of_le_one ht.le ht' (by decide : 1≤6)).trans_eq (pow_one _)
  have hδt : 10^5*δ/t ≤ t/100 := by rw [div_le_div_iff₀ ht (by norm_num)];rw [hmi] at hd';nlinarith only [hd',hq]
  have hδ : δ≤t/1000 := by rw [hmi] at hd';nlinarith only [hd',hq,hq',ht.le]
  have hDD : 2*D≤t/100 := by rw [hmi] at hD;nlinarith only [hD,h8,ht.le]
  have hpow : (t*M)^(-2:ℤ) = t^6/(10^48) := by
    have hM' : M=10^24/t^4 := by field_simp;linarith [hscale]
    rw [hM',show (-2:ℤ) = -(2:ℕ) by decide,zpow_neg,zpow_natCast]
    field_simp [ht.ne'] <;> ring
  have htail : 10^4*(t*M)^(-2:ℤ) ≤ t/100 := by rw [hpow];nlinarith only [h6,ht.le]
  have hπ := mul_le_mul_of_nonneg_right (le_of_lt Real.pi_lt_four) hd
  have hal := mul_le_mul_of_nonneg_left hl' (mul_nonneg Real.pi_pos.le hd)
  nlinarith only [hp,ho,hv,hn,hδt,hDD,htail,hδ,hπ,hal,(abs_le.mp hl).2,
    mul_le_mul_of_nonneg_right hl' ht.le,ht.le]

#print axioms density_budget
#print axioms upper_probability_arithmetic
end Work2.Quantitative
