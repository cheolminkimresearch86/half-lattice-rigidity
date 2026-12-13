module

public import Work2.W14BumpRate
public import Work2.W13DyadicCutoff

@[expose] public section

/-! Effective smoothing on the unit dyadic shell. Translation of the W8
window preserves every L1 norm. The derivative estimate is uniform in
the requested order and the chosen positive rational scale. -/
open MeasureTheory Set Filter
open scoped Convolution ContDiff Topology
namespace Work2.Arithmetic.EffectiveCutoff
open Work2.Cutoffs

def jetCost (j : ℕ) (η : ℚ) : ℚ := 18*(jetSumQ j:ℚ)*(η⁻¹)^j

theorem jetCost_nonneg (j : ℕ) {η : ℚ} (hp : 0<η) : 0 ≤ jetCost j η := by
  unfold jetCost
  positivity

noncomputable section
variable {η : ℝ} (hp : 0<η) (hu : η≤1/4)

def pulse (x : ℝ) := window (scaleKernel baseKernel η hp) ((1-η)/2) (x-3/2)
def weight (x : ℝ) : ℂ := (pulse hp x : ℂ)

theorem pulse_smooth : ContDiff ℝ ∞ (pulse hp) :=
  (window_smooth _ (scaleKernel_smooth baseKernel baseKernel_smooth η hp) ((1-η)/2)).comp
    (contDiff_id.sub contDiff_const)

theorem smooth : ContDiff ℝ ∞ (weight hp) :=
  Complex.ofRealCLM.contDiff.comp (pulse_smooth hp)

theorem supported : tsupport (weight hp) ⊆ Icc (1:ℝ) 2 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have h : window (scaleKernel baseKernel η hp) ((1-η)/2) (x-3/2) ≠ 0 :=
    fun he => hx (by simp [weight,pulse,he])
  obtain ⟨hl,hr⟩ := window_support _ _ (subset_closure h)
  constructor <;> linarith

theorem compact : HasCompactSupport (weight hp) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (supported hp)

theorem pulse_nonneg (x : ℝ) : 0 ≤ pulse hp x := window_nonneg _ _ _
theorem pulse_le_one (x : ℝ) : pulse hp x ≤ 1 := window_le_one _ _ _
theorem norm_le (x : ℝ) : ‖weight hp x‖ ≤ 1 := by
  rw [weight,Complex.norm_of_nonneg (pulse_nonneg hp _)]
  exact pulse_le_one hp x

theorem plateau {x : ℝ} (hx : x ∈ Icc (1+η) (2-η)) : weight hp x = 1 := by
  rw [weight,pulse,window_plateau _ _ _ (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩),
    Complex.ofReal_one]

include hu in
theorem pulse_mass : (∫ x, pulse hp x) = 1-η := by
  unfold pulse
  rw [integral_sub_right_eq_self,window_integral _ _ (by linarith)]
  ring

include hu in
theorem mass : (∫ x, weight hp x) = ((1-η:ℝ):ℂ) := by
  unfold weight
  rw [integral_complex_ofReal,pulse_mass hp hu]

include hu in
theorem mass_norm : ‖∫ x, weight hp x‖ ≤ 1 := by
  rw [mass hp hu,Complex.norm_of_nonneg (by linarith : 0≤1-η)]
  linarith

theorem outside {T s : ℝ} (ht : 0<T) (hs : s∉Ioc T (2*T)) : weight hp (s/T)=0 := by
  by_cases h : s≤T
  · have hz : Iio (1:ℝ) ⊆ {x | weight hp x = 0} := by
      intro x hx
      exact image_eq_zero_of_notMem_tsupport (fun hh => not_lt_of_ge ((supported hp hh).1) hx)
    have hu := closure_minimal hz (isClosed_eq (smooth hp).continuous continuous_const)
    rw [closure_Iio] at hu
    exact hu (show s/T≤1 from (div_le_iff₀ ht).mpr (by simpa using h))
  · apply image_eq_zero_of_notMem_tsupport
    intro hx
    exact hs ⟨lt_of_not_ge h,(div_le_iff₀ ht).mp ((supported hp hx).2)⟩

private theorem support_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ→E} {J : Set ℝ} (hJ : IsClosed J) (hf : Function.support f⊆J) (n : ℕ) :
    Function.support (iteratedDeriv n f)⊆J := by
  induction n with
  | zero => simpa using! hf
  | succ n ih => rw [iteratedDeriv_succ];exact support_deriv_subset.trans (closure_minimal ih hJ)

private theorem complex_jet {g : ℝ→ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    iteratedDeriv n (fun t => (g t:ℂ)) = fun t => ((iteratedDeriv n g t:ℝ):ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext x
    exact ((hg.differentiable_iteratedDeriv n (by exact_mod_cast (ENat.natCast_lt_top n)) x).hasDerivAt.ofReal_comp).deriv

private theorem jet_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n g) := by
  induction n with
  | zero => simpa using! hg
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private theorem kernel_jet_integrable {γ : ℝ} (K : Kernel γ) (hk : ContDiff ℝ ∞ K.density)
    (j : ℕ) : Integrable (iteratedDeriv j K.density) :=
  (jet_smooth hk j).continuous.integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (support_jet isClosed_Icc K.support j) isClosed_Icc))

private theorem window_jet {γ : ℝ} (K : Kernel γ) (hk : ContDiff ℝ ∞ K.density)
    (r : ℝ) (j : ℕ) :
    iteratedDeriv j (window K r) = box r ⋆ iteratedDeriv j K.density := by
  induction j with
  | zero => simp [window]
  | succ j ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    have hc : HasCompactSupport (iteratedDeriv j K.density) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (support_jet isClosed_Icc K.support j) isClosed_Icc)
    funext x
    exact (hc.hasDerivAt_convolution_right _ (box_integrable r).locallyIntegrable
      ((jet_smooth hk j).of_le (by simp)) x).deriv

private theorem base_jet_bound (j : ℕ) :
    (∫ x, ‖iteratedDeriv j baseKernel.density x‖) ≤ 18*(jetSumQ j:ℝ) := by
  let J := Icc (-(1/2):ℝ) (1/2)
  have hs := support_jet isClosed_Icc baseKernel.support j
  have hi := kernel_jet_integrable _ baseKernel_smooth j
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=J)
    (fun t ht => by simp [show iteratedDeriv j baseKernel.density t=0 from not_ne_iff.mp (fun he => ht (hs he))])]
  have hle := setIntegral_mono_on (μ:=volume) (s:=J) (g:=fun _ : ℝ => 18*(jetSumQ j:ℝ)) hi.norm.integrableOn
    (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc (fun t _ => by
      rw [Real.norm_eq_abs]
      exact (baseKernel_derivative_bound j t).trans
        (by exact_mod_cast Nat.mul_le_mul_left 18 (bumpDerivativeBound_le_jetSumQ j)))
  have hJ : volume.real J=1 := by norm_num [J,measureReal_def,Real.volume_Icc]
  simpa [setIntegral_const,hJ] using! hle

private theorem scaled_jet (j : ℕ) (x : ℝ) :
    iteratedDeriv j (scaleKernel baseKernel η hp).density x =
      η⁻¹ * ((η⁻¹)^j * iteratedDeriv j baseKernel.density (x/η)) := by
  change iteratedDeriv j (fun u => η⁻¹ * baseKernel.density (u/η)) x = _
  rw [iteratedDeriv_const_mul_field]
  simp_rw [div_eq_inv_mul]
  rw [iteratedDeriv_comp_const_mul (baseKernel_smooth.of_le (by exact_mod_cast (le_top : (j:ℕ∞)≤⊤)))]

private theorem scaled_jet_bound (j : ℕ) :
    (∫ x, ‖iteratedDeriv j (scaleKernel baseKernel η hp).density x‖) ≤
      18*(jetSumQ j:ℝ)*(η⁻¹)^j := by
  simp_rw [scaled_jet hp j, norm_mul, Real.norm_eq_abs (η⁻¹), abs_of_pos (inv_pos.mpr hp),norm_pow,
    Real.norm_eq_abs (η⁻¹), abs_of_pos (inv_pos.mpr hp)]
  rw [integral_const_mul,integral_const_mul, Measure.integral_comp_div (fun t => ‖iteratedDeriv j baseKernel.density t‖) η,abs_of_pos hp,smul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (base_jet_bound j) (show 0 ≤ (η⁻¹)^j by positivity))
  apply le_of_eq
  field_simp

private theorem pointwise_jet (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv j (weight hp) x‖ ≤ 18*(jetSumQ j:ℝ)*(η⁻¹)^j := by
  let K := scaleKernel baseKernel η hp
  have hk := scaleKernel_smooth baseKernel baseKernel_smooth η hp
  unfold weight
  rw [complex_jet (pulse_smooth hp),Complex.norm_real]
  unfold pulse
  rw [iteratedDeriv_comp_sub_const,window_jet _ hk]
  dsimp only
  rw [convolution_eq_swap]
  refine (norm_integral_le_of_norm_le (kernel_jet_integrable _ hk j).norm ?_).trans (scaled_jet_bound hp j)
  apply ae_of_all
  intro y
  change ‖box ((1-η)/2) (x-3/2-y) * iteratedDeriv j K.density y‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (box_nonneg _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (box_le_one _ _)

theorem jet_bound {a : ℚ} (hp : 0<(a:ℝ)) (j : ℕ) :
    (∫ x,‖iteratedDeriv j (weight hp) x‖) ≤ (jetCost j a:ℝ) := by
  have hs := support_jet isClosed_Icc (subset_closure.trans (supported hp)) j
  have hi : Integrable (iteratedDeriv j (weight hp)) := ((smooth hp).continuous_iteratedDeriv j
    (by exact_mod_cast (le_top : (j:ℕ∞)≤⊤))).integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hs isClosed_Icc))
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc (1:ℝ) 2)
    (fun t ht => by simp [show iteratedDeriv j (weight hp) t=0 from not_ne_iff.mp (fun he => ht (hs he))])]
  have hle := setIntegral_mono_on (μ:=volume) (s:=Icc (1:ℝ) 2) (g:=fun _ : ℝ => (jetCost j a:ℝ)) hi.norm.integrableOn
    (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc (fun t _ => by
      rw [jetCost]
      push_cast
      exact pointwise_jet hp j t)
  have hJ : volume.real (Icc (1:ℝ) 2) =1 := by norm_num [measureReal_def,Real.volume_Icc]
  simpa [setIntegral_const,hJ] using! hle

#print axioms jetCost
#print axioms smooth
#print axioms supported
#print axioms plateau
#print axioms mass
#print axioms jet_bound
end
end Work2.Arithmetic.EffectiveCutoff
