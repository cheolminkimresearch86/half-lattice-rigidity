module

public import Work2.W8SharpSinc

@[expose] public section

/-! The sharper universal short-interval pair bound, without a lattice
hypothesis, from second-order strict matching.  Exact strict tests approach
the boundary sinc-square test only after taking the reference limit. -/
open MeasureTheory Set Filter
open scoped FourierTransform Topology
noncomputable section
namespace Work2.Cutoffs

private def ε (n : ℕ) : ℝ := (1/((n:ℝ)+1))/4
private def r (n : ℕ) := 1-2*ε n
private theorem ε_pos (n : ℕ) : 0<ε n := by dsimp [ε];positivity
private theorem ε_small (n : ℕ) : ε n≤1/4 := by
  have h : 1/((n:ℝ)+1)≤1 := (div_le_one₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  dsimp [ε];linarith
private theorem r_range (n : ℕ) : 1/2≤r n ∧ r n≤1 := by dsimp [r];constructor <;> linarith [ε_small n,ε_pos n]
private theorem ε_tendsto : Tendsto ε atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (1/((n:ℝ)+1))/4) atTop (𝓝 0)
  simpa using! (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const 4
private theorem r_tendsto : Tendsto r atTop (𝓝 1) := by
  simpa [r] using! (tendsto_const_nhds (x := (1:ℝ))).sub (ε_tendsto.const_mul 2)

private def F (n : ℕ) : SchwartzMap ℝ ℂ := sincSquareTaper (r n/2) (ε n) (by linarith [(r_range n).1]) (ε_pos n)
private def physical (n : ℕ) (x : ℝ) := sineKernel (r n*x)^2*chi (ε n*x)

private theorem F_apply (n : ℕ) (x : ℝ) : F n x=(physical n x:ℂ) := by
  rw [F,sincSquareTaper_apply,show 2*(r n/2)=r n by ring];rfl
private theorem F_band (n : ℕ) : tsupport (𝓕 ((F n) : ℝ → ℂ)) ⊆ Icc (-(r n+ε n)) (r n+ε n) := by
  convert! sincSquareTaper_band (r n/2) (ε n) (by linarith [(r_range n).1]) (ε_pos n) using 2 <;> ring

private theorem F_reference : Tendsto (fun n => pairReferenceValue (F n)) atTop (𝓝 (1/3)) := by
  rw [←sinc_reference_integral]
  change Tendsto (fun n => ∫ x, (F n x).re*(1-sineKernel x^2)) _ _
  simp only [F_apply,Complex.ofReal_re]
  let B (x : ℝ) := 4*(1+‖x‖)^(-(2:ℝ))
  apply tendsto_integral_of_dominated_convergence B
  · intro n
    have he (x : ℝ) : physical n x = (F n x).re := by rw [F_apply,Complex.ofReal_re]
    simp_rw [he]; apply Continuous.aestronglyMeasurable;fun_prop
  · exact (integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=2) (by norm_num)).const_mul 4
  · intro n;apply ae_of_all;intro x
    have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_sineKernel_scaled_le (r n) x (r_range n).1) 2
    rw [sq_abs,div_pow] at hs
    have hS := pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one x) (n:=2)
    rw [sq_abs] at hS
    have hn : 0≤physical n x := mul_nonneg (sq_nonneg _) (chi_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg hn (by linarith))]
    apply (mul_le_of_le_one_right hn (by linarith [sq_nonneg (sineKernel x)])).trans
    apply (mul_le_of_le_one_right (sq_nonneg _) (chi_le_one _)).trans
    apply hs.trans_eq
    change 2^2/(1+|x|)^2 = 4*(1+‖x‖)^(-(2:ℝ))
    rw [Real.norm_eq_abs,Real.rpow_neg (by positivity : 0≤1+|x|),Real.rpow_two];ring
  · apply ae_of_all;intro x
    have hχ : Continuous chi := by
      have he : chi=fun t => (chiTest t).re := funext (fun t => by rw [chiTest_apply,Complex.ofReal_re])
      rw [he];exact Complex.continuous_re.comp chiTest.continuous
    have hr : Tendsto (fun n => sineKernel (r n*x)) atTop (𝓝 (sineKernel x)) :=
      continuous_sineKernel.continuousAt.tendsto.comp (by simpa using! r_tendsto.mul_const x)
    have he : Tendsto (fun n => chi (ε n*x)) atTop (𝓝 1) := by
      rw [←chi_zero]
      exact hχ.continuousAt.tendsto.comp (by simpa using! ε_tendsto.mul_const x)
    simpa only [physical,mul_one] using! (((hr.pow 2).mul he).mul_const (1-sineKernel x^2))

private theorem transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Model.Config} (hX : Measurable X) (hs : Model.Stationary P X) (hm : Model.LocalMoment P X 2)
    (h₂ : Model.Matches P X 2) {d : ℝ} (hd : d≤1/2) (n : ℕ) :
    (Model.factorialPairReduced P X).real (Icc (-d) d)*((2/Real.pi)^2*(1-Real.pi*ε n)) ≤ pairReferenceValue (F n) := by
  let μ := Model.factorialPairReduced P X
  haveI : IsFiniteMeasureOnCompacts μ := Model.finiteOnCompacts_factorialPairReduced hX hm
  have hi := W8.integrable_schwartz_factorial hX hs hm (F n)
  have hmatch := W8.factorial_match_strict hX hs hm h₂ (F n) (by unfold r; linarith [ε_pos n] : r n+ε n<1) (F_band n) hi
  have he : (∫ x, (F n x).re ∂μ)=pairReferenceValue (F n) := by
    rw [W8.pairReference_re,←hmatch];exact integral_re hi
  let B := Icc (-d) d
  let c := (2/Real.pi)^2*(1-Real.pi*ε n)
  have hc : Integrable (B.indicator (fun _ => c)) μ := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hle (x : ℝ) : B.indicator (fun _ => c) x ≤ (F n x).re := by
    rw [F_apply,Complex.ofReal_re]
    by_cases hx : x∈B
    · rw [indicator_of_mem hx]
      have hxr := (abs_le.mpr hx).trans hd
      have hrp : 0≤r n := by linarith [(r_range n).1]
      have hsr := sinc_sq_lower_half (x:=r n*x) (by rw [abs_mul,abs_of_nonneg hrp];exact (mul_le_of_le_one_left (abs_nonneg x) (r_range n).2).trans hxr)
      have hχ := (abs_le.mp (chi_error (ε n*x))).2
      rw [abs_mul,abs_of_nonneg (ε_pos n).le] at hχ
      have h' : 1-Real.pi*ε n ≤ chi (ε n*x) := by nlinarith [mul_le_mul_of_nonneg_left hxr (mul_nonneg Real.pi_pos.le (ε_pos n).le)]
      exact mul_le_mul_of_nonneg_right hsr (chi_nonneg _) |>.trans' (mul_le_mul_of_nonneg_left h' (sq_nonneg _))
    · rw [indicator_of_notMem hx];exact mul_nonneg (sq_nonneg _) (chi_nonneg _)
  have hh := integral_mono hc hi.re hle
  rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,RCLike.re_eq_complex_re,he] at hh
  exact hh

theorem sharp_pair_mass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Model.Config} (hX : Measurable X) (hs : Model.Stationary P X) (hm : Model.LocalMoment P X 2)
    (h₂ : Model.Matches P X 2) {d : ℝ} (hd : d≤1/2) :
    (Model.factorialPairReduced P X).real (Icc (-d) d) ≤ Real.pi^2/12 := by
  let m := (Model.factorialPairReduced P X).real (Icc (-d) d)
  have hl : Tendsto (fun n => m*((2/Real.pi)^2*(1-Real.pi*ε n))) atTop (𝓝 (m*(2/Real.pi)^2)) := by
    simpa using! (((tendsto_const_nhds (x:=(1:ℝ))).sub (ε_tendsto.const_mul Real.pi)).const_mul ((2/Real.pi)^2)).const_mul m
  have hh := le_of_tendsto_of_tendsto hl F_reference (Eventually.of_forall (transfer hX hs hm h₂ hd))
  rw [div_pow,mul_div_assoc',div_le_iff₀ (sq_pos_of_pos Real.pi_pos)] at hh
  change m≤_
  linarith

#print axioms sharp_pair_mass
end Work2.Cutoffs
