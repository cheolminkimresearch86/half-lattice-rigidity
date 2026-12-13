module

public import W15Fourier
public import Work2.W12WeilEffective

@[expose] public section

/-! Uniform residue and gamma error on a fixed compact range of physical heights.
The radius in the translated formula is enlarged before taking its ceiling. -/
noncomputable section
open MeasureTheory Set
open scoped FourierTransform
namespace Work2.Arithmetic

theorem effective_second_fourier_l1 (g : SchwartzMap ℝ ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ x, ‖g x‖ ≤ A / (1+|x|)^4) {r : ℝ} (hr : 0≤r)
    (hs : tsupport (𝓕 (g:ℝ→ℂ)) ⊆ Icc (-r) r) :
    (∫ x, ‖iteratedDeriv 2 (𝓕 (g : ℝ→ℂ)) x‖) ≤ (2*r)*(128*A) := by
  let J := Icc (-r) r
  have supp (n : ℕ) : Function.support (iteratedDeriv n (𝓕 (g:ℝ→ℂ))) ⊆ J := by
    induction n with
    | zero =>
      rw [iteratedDeriv_zero]
      exact subset_tsupport _ |>.trans hs
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact support_deriv_subset.trans (closure_minimal ih isClosed_Icc)
  have hv : volume.real J = 2*r := by
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=J) (fun x hx => by
    rw [show iteratedDeriv 2 (𝓕 (g : ℝ→ℂ)) x=0 from not_ne_iff.mp (fun he => hx (supp 2 he)),norm_zero])]
  have hm := integral_mono_of_nonneg (μ:=volume.restrict J)
    (f:=fun x => ‖iteratedDeriv 2 (𝓕 (g : ℝ→ℂ)) x‖)
    (ae_of_all _ (fun _ => norm_nonneg _))
    (integrableOn_const (C:=128*A) (s:=J) measure_Icc_lt_top.ne)
    (ae_of_all _ (effective_second_fourier g hA hg))
  simpa only [setIntegral_const,hv,smul_eq_mul] using hm

theorem effective_gamma_l1 (g : SchwartzMap ℝ ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ x, ‖g x‖ ≤ A / (1+|x|)^4) :
    (∫ x : ℝ, (1+|x|)*‖g x‖) ≤ 2*A := by
  apply (effective_weighted_norm g hA hg (fun x => (1+|x|)*‖g x‖) zero_le_one (fun x => by positivity) ?_).trans_eq
  · ring
  · intro x
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (le_add_of_nonneg_right (abs_nonneg x)) (by decide)) (norm_nonneg _)

theorem effective_height {T : ℝ} (ht : (3:ℝ)^8 ≤ T) : Real.exp 7 ≤ T ∧ 1 ≤ Real.log T := by
  have he : Real.exp 7 ≤ T := calc
    Real.exp 7 = Real.exp 1 ^ (7:ℕ) := by rw [←Real.exp_nat_mul]; norm_num
    _ ≤ 3^7 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    _ ≤ 3^8 := by norm_num
    _ ≤ T := ht
  exact ⟨he,(Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans (by linarith))⟩

theorem effective_weil_constant (g : SchwartzMap ℝ ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ x, ‖g x‖ ≤ A / (1+|x|)^4)
    (hs : tsupport (𝓕 (g:ℝ→ℂ)) ⊆ Icc (-2) 2) :
    explicitWeilConstant g 2 1 2 ≤ 1106*A := by
  unfold explicitWeilConstant
  rw [show ⌈(2:ℝ)/2⌉₊+1 = 2 by norm_num]
  dsimp only
  linarith [effective_second_fourier_l1 g hA hg (by norm_num : (0:ℝ)≤2) hs, effective_gamma_l1 g hA hg]

theorem effective_weil (rh : RiemannHypothesis) (g : SchwartzMap ℝ ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ x, ‖g x‖ ≤ A / (1+|x|)^4) {b T s : ℝ} (hb : b ≤ 2)
    (hs : tsupport (𝓕 (g:ℝ→ℂ)) ⊆ Icc (-b) b) (ht : (3:ℝ)^8 ≤ T)
    (hw : s ∈ Icc T (2*T)) :
    ‖physicalZeroStatistic (CountBridge.actual_normalizedCounting rh) g s T - (∫ x,g x) -
      primeSeries T (𝓕 (g:ℝ→ℂ)) s‖ ≤ 1200*A / Real.log T := by
  have hs' := hs.trans (Icc_subset_Icc (neg_le_neg hb) hb)
  obtain ⟨he,hl⟩ := effective_height ht
  apply (Weil.Native.actual_weil_local_bound rh g (by norm_num : (0:ℝ)≤2)
    (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<2) hs' he (by simpa using hw)).trans
  apply div_le_div_of_nonneg_right _ (by linarith)
  linarith [effective_weil_constant g hA hg hs']

#print axioms effective_second_fourier_l1
#print axioms effective_weil_constant
#print axioms effective_weil
end Work2.Arithmetic
