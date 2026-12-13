module
public import Work2.W13PhysicalBroad
import all Work2.W9PrimeOffDiagonal
import all Work2.W13PhysicalBroad
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Hard height cutoffs for the narrow eightfold test. No smoothing and
no convergence theorem enters the estimates. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped FourierTransform ComplexConjugate ENNReal
namespace Work2.Arithmetic
set_option maxHeartbeats 1200000

private theorem phase_norm_one (s l : ℝ) : ‖primeHeightPhase s l‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem hard_phase_integral (a b l R : ℝ) (hab : a ≤ b) (hr : 0<R)
    (hl : 1/(2*R)≤|l|) : ‖∫ s in Ioc a b, primeHeightPhase s l‖ ≤ 4*R := by
  have hp : 0 < |l| := lt_of_lt_of_le (by positivity) hl
  let c : ℂ := -(l:ℂ)*Complex.I
  have hcn : ‖c‖ = |l| := by simp [c]
  have hc : c≠0 := norm_pos_iff.mp (hcn.symm ▸ hp : 0<‖c‖)
  have he (s : ℝ) : primeHeightPhase s l = Complex.exp (c*s) := by
    unfold primeHeightPhase c
    push_cast
    ring_nf
  rw [←intervalIntegral.integral_of_le hab]
  simp_rw [he]
  rw [integral_exp_mul_complex hc,←he,←he,norm_div,hcn,div_le_iff₀ hp]
  apply (_root_.norm_sub_le _ _).trans
  rw [phase_norm_one,phase_norm_one]
  linarith [(div_le_iff₀ (by positivity : 0<2*R)).mp hl]

theorem hard_prime_off_diagonal {k : ℕ} {T : ℝ} (hT : 1<T) (b C : Fin k→ℝ)
    (hb : ∀ i,0≤b i) (hC : ∀ i,0≤C i) (G : Fin k→ℝ→ℂ)
    (hG : ∀ i x,‖G i x‖≤C i) (hs : ∀ i, Function.support (G i) ⊆ Icc (-b i) (b i)) :
    ‖(∫ s in Ioc (T/4) (4*T), ∏ i,primeSeries T (G i) s) -
      primeDiagonal T b G * ((4*T-T/4:ℝ):ℂ)‖ ≤
        4*(∏ i,4*b i*C i)*T^(∑ i,b i) := by
  let Δ := ∑ i,b i
  let R := T^(Δ/2)
  let A (q : ∀ i,PrimeMode T (b i)) := ∏ i,modeCoefficient T (b i) (G i) (q i)
  let l (q : ∀ i,PrimeMode T (b i)) := Real.log ((modeProduct q true:ℝ)/modeProduct q false)
  have hp : 0<T := by linarith
  have hr : 0<R := Real.rpow_pos_of_pos hp _
  have coeff : ∑ q : ∀ i,PrimeMode T (b i), ‖A q‖ ≤ (∏ i,4*b i*C i)*R := by
    simp only [A,norm_prod]
    rw [←Fintype.prod_sum (fun i q => ‖modeCoefficient T (b i) (G i) q‖)]
    have W := Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      (fun i _ => sum_mode_coefficient hT (hb i) (hC i) (G i) (hG i))
    rw [Finset.prod_mul_distrib] at W
    convert W using 2
    dsimp [R,Δ]
    rw [←Real.rpow_sum_of_pos hp,Finset.sum_div]
  have ew (s : ℝ) : (∏ i,primeSeries T (G i) s) =
      ∑ q : ∀ i, PrimeMode T (b i), A q*primeHeightPhase s (l q) := by
    simp_rw [←fun i => primePolynomial_eq_series hT (G i) (hs i)]
    simp only [primePolynomial,Fintype.prod_sum,Finset.prod_mul_distrib,phase_sum,signed_log_product]
    rfl
  have hi (q : ∀ i,PrimeMode T (b i)) :
      IntegrableOn (fun s => A q * primeHeightPhase s (l q)) (Ioc (T/4) (4*T)) :=
    (show Continuous (fun s => A q * primeHeightPhase s (l q)) by unfold primeHeightPhase; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hd (q : ∀ i, PrimeMode T (b i)) :
      ‖A q*(∫ s in Ioc (T/4) (4*T), primeHeightPhase s (l q)) -
        (if modeProduct q true=modeProduct q false then A q else 0) * ((4*T-T/4:ℝ):ℂ)‖ ≤
        ‖A q‖*(4*R) := by
    by_cases hEq : modeProduct q true=modeProduct q false
    · have e : l q=0 := by
        simp [l,hEq,div_self (show (modeProduct q false:ℝ)≠0 by exact_mod_cast (modeProduct_pos q false).ne')]
      rw [ite_eq_left hEq,e]
      simp only [primeHeightPhase,mul_zero,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero]
      rw [setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith),Complex.real_smul,mul_one,sub_self,norm_zero]
      positivity
    · rw [ite_eq_right hEq,zero_mul,sub_zero,norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact hard_phase_integral _ _ _ _ (by linarith) hr
        (off_diagonal_gap (modeProduct_pos q true) (modeProduct_pos q false) hEq (modeProduct_bound hp q) hr)
  simp_rw [ew,integral_finsetSum _ (fun q _ => hi q),integral_const_mul]
  rw [primeDiagonal,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun q _ => hd q)).trans ?_)
  rw [←Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right coeff (by positivity : 0≤4*R)).trans_eq ?_
  have hR : R*R=T^(∑ i,b i) := by
    unfold R Δ
    rw [←Real.rpow_add hp,add_halves]
  rw [←hR]
  ring


/-- Uniform estimate for the broad eighth power of a narrow real test. -/
theorem hard_prime_eighth (g : SchwartzMap ℝ ℂ) (hg : ∀ x, conj (g x) = g x)
    (hs : tsupport (𝓕 (g : ℝ → ℂ)) ⊆ Icc (-(51/800):ℝ) (51/800))
    (hG : ∀ x, ‖𝓕 (g : ℝ → ℂ) x‖ ≤ 32) {T : ℝ} (hT : 1<T)
    {D : ℝ} (hD : 0≤D)
    (hd : ‖primeDiagonal T (fun _ : Fin 8 => (51/800:ℝ)) (fun _ => 𝓕 (g : ℝ → ℂ))‖ ≤ D) :
    (∫⁻ s in Ioc (T/4) (4*T), (ENNReal.ofReal ‖primeSeries T (𝓕 (g:ℝ→ℂ)) s‖)^8) ≤
      ENNReal.ofReal T * ENNReal.ofReal (4*D+4*(204/25)^8) := by
  let b := fun _ : Fin 8 => (51/800:ℝ)
  let G := 𝓕 (g:ℝ→ℂ)
  let P := primeSeries T G
  let d := primeDiagonal T b (fun _ => G)
  have hp := zero_lt_one.trans hT
  have hr (s : ℝ) : (∏ _ : Fin 8, P s) = ((‖P s‖^8:ℝ):ℂ) := by
    have hreal : conj (P s) = P s := primeSeries_real_of_real g hg T s
    obtain ⟨r,eq⟩ := Complex.conj_eq_iff_real.mp hreal
    rw [eq,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.norm_real,
      Real.norm_eq_abs, (show Even (8:ℕ) by decide).pow_abs,Complex.ofReal_pow]
  have hoff :
      ‖(∫ s in Ioc (T/4) (4*T), ∏ _ : Fin 8, P s) - d * ((4*T-T/4 : ℝ):ℂ)‖ ≤
        4*(204/25)^8 * T := by
    apply (hard_prime_off_diagonal hT b (fun _ => 32) (fun _ => by unfold b;norm_num)
      (fun _ => by norm_num) (fun _ => G) (fun _ => hG)
      (fun _ => (subset_tsupport _).trans hs)).trans
    have hex : ∑ i,b i ≤ (1:ℝ) := by norm_num [b]
    have he : T^(∑ i,b i) ≤ T := (Real.rpow_le_rpow_of_exponent_le hT.le hex).trans_eq (Real.rpow_one T)
    have he' : (∏ i,4*b i*(32:ℝ)) = (204/25:ℝ)^8 := by norm_num [b]
    rw [he']
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hnorm : ‖d * ((4*T-T/4 : ℝ):ℂ)‖ ≤ 4*D*T := by
    rw [norm_mul,Complex.norm_of_nonneg (by linarith : 0 ≤ 4*T-T/4)]
    refine (mul_le_mul_of_nonneg_right hd (by linarith : 0≤4*T-T/4)).trans ?_
    nlinarith
  have ht : ‖∫ s in Ioc (T/4) (4*T), ∏ _ : Fin 8, P s‖ ≤ T*(4*D+4*(204/25)^8) := by
    have h := (norm_sub_le_norm_sub_add_norm_sub (∫ s in Ioc (T/4) (4*T), ∏ _ : Fin 8, P s)
      (d * ((4*T-T/4 : ℝ):ℂ)) 0)
    rw [sub_zero,sub_zero] at h
    linarith
  simp_rw [hr] at ht
  have hi : IntegrableOn (fun s => ‖P s‖^8) (Ioc (T/4) (4*T)) :=
    ((primeSeries_continuous_of_band hT G ((subset_tsupport _).trans hs)).norm.pow 8).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hz (s : ℝ) : 0≤‖P s‖^8 := by positivity
  rw [integral_complex_ofReal, Complex.norm_of_nonneg (integral_nonneg hz)] at ht
  simp_rw [← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hz),←ENNReal.ofReal_mul hp.le]
  exact ENNReal.ofReal_le_ofReal ht

theorem majorant_broad_eighth {T B D : ℝ} (hT : 0<T) (hB : 0≤B) (hD : 0≤D)
    (Z P : ℝ→ℂ) (hZ : ∀ s∈Ioc (T/4) (4*T), ‖Z s‖ ≤ B+‖P s‖)
    (hP : (∫⁻ s in Ioc (T/4) (4*T),(ENNReal.ofReal ‖P s‖)^8) ≤ ENNReal.ofReal T * ENNReal.ofReal D) :
    (∫⁻ s in Ioc (T/4) (4*T),(ENNReal.ofReal ‖Z s‖)^8) ≤
      ENNReal.ofReal T * ENNReal.ofReal (4*(2*B)^8 + 2^8*D) :=
  broad_moment_domination hT hB hD 8 Z P hZ hP

#print axioms hard_phase_integral
#print axioms hard_prime_off_diagonal
#print axioms hard_prime_eighth
#print axioms majorant_broad_eighth
end Work2.Arithmetic
