module

public import Work2.W13PrimeSchwartz
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

/-! From the mixed smoothed prime moment theorem to uniform even absolute
moments on the broad height interval. Opposite prime frequencies are
conjugate for real tests. No absolute-moment estimate is assumed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform Topology ComplexConjugate ENNReal ContDiff
namespace Work2.Arithmetic

theorem primeSeries_continuous_of_band {T b : ℝ} (hT : 1<T) (G : ℝ→ℂ)
    (hs : Function.support G ⊆ Set.Icc (-b) b) : Continuous (primeSeries T G) := by
  rw [show primeSeries T G = primePolynomial T b G from (funext (primePolynomial_eq_series hT G hs)).symm]
  unfold primePolynomial primeHeightPhase
  apply continuous_finsetSum
  intro i _
  fun_prop

theorem primeSeries_real_of_real (g : ℝ→ℂ) (hg : ∀ x, conj (g x) = g x) (T s : ℝ) :
    conj (primeSeries T (𝓕 g) s) = primeSeries T (𝓕 g) s := by
  have hFourier (u : ℝ) : conj (𝓕 g u) = 𝓕 g (-u) := by
    rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,←integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    simp only [smul_eq_mul,map_mul,hg,←Complex.exp_conj,Complex.conj_ofReal,Complex.conj_I,
      mul_neg,Complex.ofReal_neg,neg_mul,map_neg,neg_neg]
  have hPhase (l : ℝ) : conj (primeHeightPhase s l) = primeHeightPhase s (-l) := by
    simp [primeHeightPhase,←Complex.exp_conj]
  unfold primeSeries
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true,ite_false,ite_true,map_add,map_mul,map_neg,
    Complex.conj_ofReal,hFourier,hPhase,neg_neg]
  exact add_comm _ _

private def broadBump : ContDiffBump (0:ℝ) := ⟨4,5,by norm_num,by norm_num⟩

private theorem broadBump_eq_one {T s : ℝ} (hT : 0<T) (hs : s∈Ioc (T/4) (4*T)) :
    broadBump (s/T)=1 := by
  apply broadBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
    abs_of_pos (div_pos (by linarith [hs.1]) hT)]
  exact (div_le_iff₀ hT).mpr hs.2

private theorem broad_integrable {T : ℝ} (hT : 0<T) (P : ℝ→ℂ) (hP : Continuous P) (m : ℕ) :
    Integrable (fun s : ℝ => broadBump (s/T)*‖P s‖^m) := by
  have hc : HasCompactSupport (fun s : ℝ => broadBump (s/T)) := by
    simp only [div_eq_mul_inv]
    exact broadBump.hasCompactSupport.comp_homeomorph (Homeomorph.mulRight₀ _ (inv_ne_zero hT.ne'))
  exact ((broadBump.continuous.comp (continuous_id.div_const T)).mul (hP.norm.pow m)).integrable_of_hasCompactSupport
    (hc.mul_right (f':=fun s => ‖P s‖^m))

/-- The bandwidth is the entire degree times the single bandwidth. -/
theorem primeSeries_broad_even (g : SchwartzMap ℝ ℂ) {b : ℝ} (hb : 0≤b)
    (hs : tsupport (𝓕 (g:ℝ→ℂ)) ⊆ Icc (-b) b)
    (hg : ∀ x, conj (g x) = g x) {m : ℕ} (hm : Even m) (hband : (m:ℝ)*b < 2) :
    ∃ D : ℝ, 0≤D ∧ ∀ᶠ T : ℝ in atTop,
      (∫⁻ s in Ioc (T/4) (4*T), (ENNReal.ofReal ‖primeSeries T (𝓕 (g:ℝ→ℂ)) s‖)^m) ≤
        ENNReal.ofReal T * ENNReal.ofReal D := by
  let w := fun x : ℝ => (broadBump x : ℂ)
  let G := 𝓕 (g:ℝ→ℂ)
  have hw : ContDiff ℝ ∞ w := Complex.ofRealCLM.contDiff.comp broadBump.contDiff
  have hc : HasCompactSupport w := broadBump.hasCompactSupport.comp_left Complex.ofReal_zero
  let L := mixedWick (fun _ : Fin m => G) * (∫ x : ℝ,w x)
  have hlim := prime_series_schwartz_wick (fun _ : Fin m => b) (fun _ => g) (fun _ => hb)
    (by simpa [nsmul_eq_mul] using hband) (fun _ => hs) hw hc
  refine ⟨‖L‖+1,by positivity,?_⟩
  filter_upwards [hlim.norm.eventually_lt_const (show ‖L‖<‖L‖+1 by linarith),
    eventually_gt_atTop (1:ℝ)] with T ht hT
  have hp := zero_lt_one.trans hT
  let P := primeSeries T G
  let f := fun s : ℝ => broadBump (s/T)*‖P s‖^m
  have hP : Continuous P := primeSeries_continuous_of_band hT G ((subset_tsupport _).trans hs)
  have hf : Integrable f := broad_integrable hp P hP m
  have hn (s : ℝ) : 0 ≤ f s := mul_nonneg broadBump.nonneg (by positivity)
  have he (s : ℝ) : w (s/T)*(∏ _i : Fin m, P s) = (f s:ℂ) := by
    have hreal : conj (P s) = P s := primeSeries_real_of_real g hg T s
    obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp hreal
    simp only [w,f,hr,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.norm_real,
      Real.norm_eq_abs,hm.pow_abs,Complex.ofReal_mul,Complex.ofReal_pow]
  change ‖(T:ℂ)⁻¹*(∫ s : ℝ,w (s/T)*(∏ _i : Fin m,P s))‖ < ‖L‖+1 at ht
  simp_rw [he] at ht
  rw [integral_complex_ofReal,norm_mul,norm_inv,Complex.norm_of_nonneg hp.le,
    Complex.norm_of_nonneg (integral_nonneg hn),inv_mul_lt_iff₀ hp] at ht
  calc
    _ = ∫⁻ s in Ioc (T/4) (4*T), ENNReal.ofReal (f s) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
      dsimp only [f]
      rw [broadBump_eq_one hp hs,one_mul,ENNReal.ofReal_pow (norm_nonneg _)]
    _ ≤ ∫⁻ s, ENNReal.ofReal (f s) := setLIntegral_le_lintegral _ _
    _ ≤ _ := by
      rw [←ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hn), ←ENNReal.ofReal_mul hp.le]
      exact ENNReal.ofReal_le_ofReal ht.le

#print axioms primeSeries_real_of_real
#print axioms primeSeries_broad_even
end Work2.Arithmetic
