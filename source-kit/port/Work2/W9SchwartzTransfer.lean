module

public import Work2.W9SchwartzOverlap
public import Work2.W9PhaseChange

@[expose] public section

/-! Full Schwartz endpoint transfer in every fixed factorial order. All tails
and the finitely many small-height zeros are included explicitly. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Work2.Arithmetic
open Model

theorem margin_domination (h : normalizedCounting) {u V : ℝ} (hu : 0≤u) (hv : u≤V) :
    1/(1+margin h V u)^2 ≤ (1+lowRadius h)^2 * (endWeight u+endWeight (V-u)) := by
  let m := min u (V-u)
  let r := margin h V u
  let B := lowRadius h
  have hm : 0≤m := le_min hu (sub_nonneg.mpr hv)
  have hr : 0≤r := le_max_left _ _
  have hB : 0≤B := lowRadius_nonneg h
  have hleft : m-B≤r := le_max_right _ _
  have hh : 1+m≤(1+B)*(1+r) := by
    nlinarith [mul_nonneg hB hr]
  have hs : (1+m)^2 ≤ (1+B)^2*(1+r)^2 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) hh 2
  have H : 1/(1+r)^2 ≤ (1+B)^2*(1/(1+m)^2) := by
    rw [mul_one_div]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hs)
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold endWeight
  rw [abs_of_nonneg hu,abs_of_nonneg (sub_nonneg.mpr hv)]
  rcases le_total u (V-u) with hle|hle
  · dsimp only [m];rw [min_eq_left hle]
    linarith [show 0≤1/(1+(V-u))^2 by positivity]
  · dsimp only [m];rw [min_eq_right hle]
    linarith [show 0≤1/(1+u)^2 by positivity]

theorem schwartz_periodic_rate {n : ℕ} (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (F : SchwartzMap (Coordinates n) ℂ) :
    ∃ D : ℝ, 0≤D ∧ ∀ V : ℝ, 1≤V →
      ‖perTest F V - signedTest h F V‖ ≤ D*(logFactor V)^n/V := by
  obtain ⟨K,hK,hF⟩ := schwartz_product_decay F 6
  obtain ⟨C,hC,hg'⟩ := hg
  let A := 2*K*(weightConstant C)^n*(1+lowRadius h)^2
  let W := ∫ u : ℝ,endWeight u
  have hW : 0≤W := integral_nonneg endWeight_nonneg
  have hA : 0≤A := by dsimp [A];have := weightConstant_nonneg hC;positivity
  refine ⟨A*(2*W),by positivity,?_⟩
  intro V hV
  have hv : 0<V := by linarith
  have hL := logFactor_one hv.le
  let M := A*(logFactor V)^n
  have hM : 0≤M := by dsimp [M];positivity
  have hi := integrable_window_tuples h ⟨C,hC,hg'⟩ F hV
  have hnorm : ‖∫ u in Ioc 0 V,repeatTuple F V u-signedTuple h F u‖ ≤ M*(2*W) := by
    apply (norm_integral_le_integral_norm _).trans
    calc
      _ ≤ ∫ u in Ioc 0 V, M*(endWeight u+endWeight (V-u)) := by
        apply integral_mono_ae (hi.1.sub hi.2).norm ((endWeight_integrableOn V).const_mul M)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        apply (overlap_pointwise h F hK hF hC hV hg' hu.1.le hu.2).trans
        have H := mul_le_mul_of_nonneg_left (margin_domination h hu.1.le hu.2)
          (show 0≤2*K*(weightConstant C*logFactor V)^n by have := weightConstant_nonneg hC; positivity)
        dsimp only [M,A]
        rw [mul_pow] at H
        convert H using 1 <;> ring
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_endWeights hv.le) hM
  rw [phase_realization F hv,signedTest,←sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv]
  change ‖(∫ u in Ioc 0 V,repeatTuple F V u) - ∫ u in Ioc 0 V,signedTuple h F u‖/V ≤ _
  rw [← integral_sub hi.1 hi.2]
  apply div_le_div_of_nonneg_right _ hv.le
  exact hnorm.trans_eq (by dsimp [M]; ring)

theorem logFactor_rate (n : ℕ) : Tendsto (fun V : ℝ => (logFactor V)^n/V) atTop (𝓝 0) := by
  have hshift : Tendsto (fun V : ℝ => 2+V) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have hl : Tendsto (fun V : ℝ => Real.log V^n/V) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
  have hinv := (tendsto_inv_atTop_zero : Tendsto (fun V : ℝ => V⁻¹) atTop (𝓝 0))
  have hh := ((hl.comp hshift).const_mul ((2:ℝ)^n)).mul ((tendsto_const_nhds (x:=(1:ℝ))).add (hinv.const_mul 2))
  simp only [mul_zero,zero_mul] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with V hv
    have := logFactor_one hv.le
    positivity
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with V hv
    have hv' : 0<V := (Real.exp_pos _).trans hv
    have h2 : 0<2+V := by linarith
    have he := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1≤2+V by linarith)
    rw [Real.log_exp] at he
    have hp := pow_le_pow_left₀ (show 0≤logFactor V by dsimp [logFactor];linarith)
      (show logFactor V≤2*Real.log (2+V) by dsimp [logFactor];linarith) n
    apply (div_le_div_of_nonneg_right hp hv'.le).trans_eq
    change (2*Real.log (2+V))^n/V = 2^n*(Real.log (2+V)^n/(2+V))*(1+2*V⁻¹)
    rw [mul_pow];field_simp [hv'.ne',h2.ne'] <;> ring

theorem periodic_signed_difference {n : ℕ} (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (F : SchwartzMap (Coordinates n) ℂ) :
    Tendsto (fun V : ℝ => perTest F V - signedTest h F V) atTop (𝓝 0) := by
  obtain ⟨D,hD,hb⟩ := schwartz_periodic_rate h hg F
  have hr := (logFactor_rate n).const_mul D
  rw [mul_zero] at hr
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hr
  filter_upwards [eventually_ge_atTop (1:ℝ)] with V hv
  simpa only [mul_div_assoc] using hb V hv

theorem periodic_limit_of_signed {n : ℕ} (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (F : SchwartzMap (Coordinates n) ℂ) {z : ℂ} (hz : Tendsto (signedTest h F) atTop (𝓝 z)) :
    Tendsto (perTest F) atTop (𝓝 z) := by
  simpa only [sub_add_cancel,zero_add] using (periodic_signed_difference h hg F).add hz

#print axioms schwartz_periodic_rate
#print axioms periodic_signed_difference
#print axioms periodic_limit_of_signed
end Work2.Arithmetic
