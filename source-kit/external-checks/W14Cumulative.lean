module

public import W14PeriodDecay
public import Work2.W13PhysicalExtension

meta import W14PeriodDecay
meta import Work2.W13PhysicalExtension

@[expose] public section

/-! An integer cutoff for passage from a dyadic estimate to the full signed
average. The input N certifies a dyadic error for every height T at least N.
The remaining initial interval is bounded explicitly by the actual signed
zero counts, including the low labels. -/
open Set Filter MeasureTheory
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W10 Work2.Model

theorem referenceWeight_le (n : ℕ) : referenceWeight n ≤ 4^n := by
  let f (x : ℝ) := (1+‖x‖)^(-(4:ℝ))
  have hi : Integrable f := integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=4) (by norm_num)
  have h0 : 0≤∫ x,f x := integral_nonneg (fun x => by unfold f; positivity)
  have hu : (∫ x,f x) ≤ 4 := by
    refine (integral_mono hi endWeight_integrable ?_).trans endWeight_mass
    intro x
    unfold f endWeight
    rw [Real.norm_eq_abs,Real.rpow_neg (by positivity),
      show (1+|x|)^(4:ℝ) = (1+|x|)^4 from Real.rpow_natCast _ 4]
    simp only [one_div]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (by linarith [abs_nonneg x]) (by decide))
  unfold referenceWeight
  rw [integral_fintype_prod_volume_eq_prod (E:=fun _ : Fin n => ℝ) (fun _ => f)]
  simpa using pow_le_pow_left₀ h0 hu n

theorem actual_signedTuple_bound (rh : RiemannHypothesis) {n : ℕ}
    (F : SchwartzMap (Coordinates n) ℂ) {K : ℚ} (hK : 0≤K)
    (hF : ∀ z, ‖F z‖ ≤ (K:ℝ)*∏ j,(1+‖z j‖)^(-(4:ℝ))) {u U : ℝ}
    (hU : 1≤U) (hu : |u|≤U) :
    ‖signedTuple (actual_normalizedCounting rh) F u - sineTest F‖ ≤
    (K:ℝ)*(1800000000000000*(2+U))^n + K*4^n := by
  have hk : 0≤(K:ℝ) := by exact_mod_cast hK
  obtain ⟨hs,hb⟩ := full_poly_bounds (actual_normalizedCounting rh)
    (show 0≤(signedCellBoundQ:ℝ) by norm_num [signedCellBoundQ]) hU hu (explicit_signed_cells rh)
  refine (_root_.norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (all_tuple_bound _ F hk hF hs).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tsum_nonneg fun _ => polyWeight_nonneg _)
        (hb.trans ?_) _) hk)
    exact mul_le_mul (actual_weight_constant rh)
      (by linarith [Real.log_le_sub_one_of_pos (show 0<2+U by linarith)])
      (zero_le_one.trans (logFactor_one (zero_le_one.trans hU))) (by norm_num)
  · exact (sine_functional_decay F hF).trans (mul_le_mul_of_nonneg_left (referenceWeight_le n) hk)

/-- A rational upper bound for the length of the residual prefix. -/
def cumulativeScaleQ (N : ℕ) : ℚ := (2*(max 2 N:ℕ):ℚ)^2

def cumulativeResidualQ (n : ℕ) (K : ℚ) (N : ℕ) : ℚ :=
  let U := cumulativeScaleQ N
  (K*(1800000000000000*(2+U))^n + K*4^n)*U

def cumulativeSignedFloor (n : ℕ) (K ε : ℚ) (N : ℕ) : ℕ :=
  ⌈max (cumulativeScaleQ N) (2*cumulativeResidualQ n K N/ε)⌉₊

private theorem phi_scale {T : ℝ} (ht : 1≤T) : 0≤phi T ∧ phi T≤T^2 := by
  have hp := zero_lt_one.trans_le ht
  refine ⟨div_nonneg (mul_nonneg hp.le (Real.log_nonneg ht)) (by positivity),?_⟩
  rw [phi,div_le_iff₀ (by positivity : 0<2*Real.pi)]
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hp.le
  nlinarith [mul_le_mul_of_nonneg_left Real.pi_gt_three.le (sq_nonneg T)]

private theorem signed_centered_integrable {n : ℕ} (rh : RiemannHypothesis)
    (F : SchwartzMap (Coordinates n) ℂ) (V : ℝ) :
    IntegrableOn (fun u => signedTuple (actual_normalizedCounting rh) F u - sineTest F) (Ioc 0 V) :=
  ((integrable_window_tuples _ (actual_signedCellGrowth rh) F (V:=max 1 V)
    (le_max_left _ _)).2.mono_set (Ioc_subset_Ioc le_rfl (le_max_right _ _))).sub
    (integrableOn_const measure_Ioc_lt_top.ne)

private theorem signed_centered_interval {n : ℕ} (rh : RiemannHypothesis)
    (F : SchwartzMap (Coordinates n) ℂ) {a b : ℝ} (ha : 0≤a) (hb : a<b) :
    (∫ u in Ioc a b,signedTuple (actual_normalizedCounting rh) F u - sineTest F) / ((b-a:ℝ):ℂ) =
    (∫ u in Ioc a b,signedTuple (actual_normalizedCounting rh) F u) / ((b-a:ℝ):ℂ) - sineTest F := by
  have hi : IntegrableOn (signedTuple (actual_normalizedCounting rh) F) (Ioc a b) :=
    (integrable_window_tuples _ (actual_signedCellGrowth rh) F (V:=max 1 b)
      (le_max_left _ _)).2.mono_set (Ioc_subset_Ioc ha (le_max_right _ _))
  rw [integral_sub hi (integrableOn_const measure_Ioc_lt_top.ne),setIntegral_const,
    Real.volume_real_Ioc_of_le hb.le,Complex.real_smul,sub_div,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hb.ne'))]

theorem cumulative_residual_spec {n : ℕ} (rh : RiemannHypothesis)
    (F : SchwartzMap (Coordinates n) ℂ) {K : ℚ} (hK : 0≤K)
    (hF : ∀ z, ‖F z‖ ≤ (K:ℝ)*∏ j,(1+‖z j‖)^(-(4:ℝ))) (N : ℕ) :
    (∫ u in Ioc 0 (phi (2*(max 2 N:ℕ))),
      ‖signedTuple (actual_normalizedCounting rh) F u - sineTest F‖) ≤ (cumulativeResidualQ n K N:ℝ) := by
  let T : ℝ := (max 2 N:ℕ)
  let U : ℝ := (2*T)^2
  have hT : 2≤T := by unfold T; exact_mod_cast le_max_left 2 N
  have hU : 1≤U := by unfold U; nlinarith
  obtain ⟨hp,hb⟩ := phi_scale (show 1≤2*T by linarith)
  let C := (K:ℝ)*(1800000000000000*(2+U))^n + K*4^n
  have hk : 0≤(K:ℝ) := by exact_mod_cast hK
  have hC : 0≤C := by unfold C; positivity
  refine (integral_mono_ae (signed_centered_integrable rh F (phi (2*T))).norm
    (integrableOn_const (C:=C) measure_Ioc_lt_top.ne) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with u hu
    exact actual_signedTuple_bound rh F hK hF hU ((abs_of_pos hu.1).le.trans (hu.2.trans hb))
  · rw [setIntegral_const,Real.volume_real_Ioc_of_le hp,sub_zero,smul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hb hC).trans_eq
    unfold cumulativeResidualQ cumulativeScaleQ C U T
    push_cast
    ring

theorem cumulative_signed_floor_spec {n : ℕ} (rh : RiemannHypothesis)
    (F : SchwartzMap (Coordinates n) ℂ) {K ε : ℚ} (hK : 0≤K) (he : 0<ε)
    (hF : ∀ z, ‖F z‖ ≤ (K:ℝ)*∏ j,(1+‖z j‖)^(-(4:ℝ))) (N : ℕ)
    (hd : ∀ T : ℝ, (N:ℝ)≤T →
      ‖dyadicAverage (signedTuple (actual_normalizedCounting rh) F) T - sineTest F‖ ≤ (ε:ℝ)/2)
    {V : ℝ} (hV : (cumulativeSignedFloor n K ε N:ℝ)≤V) :
    ‖signedTest (actual_normalizedCounting rh) F V - sineTest F‖ ≤ (ε:ℝ) := by
  let h := actual_normalizedCounting rh
  let T₀ : ℝ := (max 2 N:ℕ)
  let U : ℝ := (2*T₀)^2
  let g := fun u => signedTuple h F u - sineTest F
  have hT : 2≤T₀ := by unfold T₀; exact_mod_cast le_max_left 2 N
  have hN : (N:ℝ)≤T₀ := by unfold T₀; exact_mod_cast le_max_right 2 N
  have hU : 1≤U := by unfold U; nlinarith
  have he' : 0<(ε:ℝ) := by exact_mod_cast he
  have hc : max (cumulativeScaleQ N) (2*cumulativeResidualQ n K N/ε) ≤
      (cumulativeSignedFloor n K ε N:ℚ) := Nat.le_ceil _
  have hu : U ≤ V := by
    refine le_trans ?_ hV
    unfold U T₀
    have hx := (le_max_left _ _).trans hc
    unfold cumulativeScaleQ at hx
    exact_mod_cast hx
  have hr : 2*(cumulativeResidualQ n K N:ℝ) ≤ V*(ε:ℝ) := by
    rw [←div_le_iff₀ he']
    exact le_trans (by exact_mod_cast (le_max_right _ _).trans hc) hV
  have hv : 0<V := lt_of_lt_of_le zero_lt_one (hU.trans hu)
  have hφ : phi T₀≤V := (phi_scale (show 1≤T₀ by linarith)).2.trans
    (le_trans (show T₀^2≤U by unfold U; nlinarith) hu)
  obtain ⟨B,hB,hTB⟩ := ((phi_infty.eventually_ge_atTop V).and (eventually_ge_atTop T₀)).exists
  obtain ⟨H,hH,hHV⟩ := intermediate_value_Icc hTB (f:=phi)
    (Real.continuous_mul_log.div_const _).continuousOn ⟨hφ,hB⟩
  have hg (T : ℝ) (ht : T₀≤T) : ‖dyadicAverage g T‖ ≤ (ε:ℝ)/2 := by
    have hl : 1≤T := by linarith
    have hlt : phi T<phi (2*T) := phi_strict hl (show 1≤2*T by linarith) (by linarith)
    unfold dyadicAverage g h
    rw [signed_centered_interval rh F (phi_scale hl).1 hlt]
    exact hd _ (hN.trans ht)
  have hh := dyadic_error_bound g (fun _ _ => signed_centered_integrable rh F _)
    T₀ ((ε:ℝ)/2) hT (by positivity) hg H hH.1
  rw [hHV] at hh
  have hb := hh.trans (add_le_add le_rfl (cumulative_residual_spec rh F hK hF N))
  have hi := signed_centered_interval rh F le_rfl hv
  rw [sub_zero] at hi
  change ‖(∫ u in Ioc 0 V,signedTuple (actual_normalizedCounting rh) F u) / (V:ℂ) - sineTest F‖ ≤ _
  rw [←hi,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv,div_le_iff₀ hv]
  exact hb.trans (by linarith only [hr])

#eval cumulativeSignedFloor 3 10 (1/100) 20
#check cumulative_signed_floor_spec
#print axioms referenceWeight_le
#print axioms actual_signedTuple_bound
#print axioms cumulative_residual_spec
#print axioms cumulative_signed_floor_spec
end Work2.Arithmetic.CountBridge
