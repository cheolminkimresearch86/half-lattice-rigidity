module

public import Work2.W9PhysicalCell
public import Work2.W9SignedPhysical
public import Work2.W9TensorRates
public import Work2.W8AbsoluteCells

@[expose] public section

/-! Summing the scaled physical cell moment bounds, using Hölder before
summing the n independent integer cell labels. -/
noncomputable section
open Finset MeasureTheory Set Filter
open scoped ENNReal
namespace Work2.Arithmetic
open W10

theorem weighted_moment_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 0<n) (N : ℤ→Ω→ℝ≥0∞) (hN : ∀ j, Measurable (N j)) (w B : ℤ→ℝ≥0∞) (M : ℝ≥0∞)
    (hcell : ∀ j,(∫⁻ s,(N j s)^n ∂μ) ≤ M*(B j)^n) :
    (∫⁻ s,(∑' j,w j*N j s)^n ∂μ) ≤ M*(∑' j,w j*B j)^n := by
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  let r := 1/(n:ℝ)
  have hr : 0≤r := by dsimp [r];positivity
  have hrm : r*(n:ℝ)=1 := by simp [r,hn']
  have root (x : ℝ≥0∞) : (x^n)^r=x := by rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,mul_comm,hrm,ENNReal.rpow_one]
  have hz (x : ℝ≥0∞) : (x^r)^n=x := by rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,hrm,ENNReal.rpow_one]
  have hprod (j : Fin n→ℤ) : (∫⁻ s,∏ i,N (j i) s ∂μ) ≤ M*∏ i,B (j i) := by
    have hp : (∑ _i : Fin n,r)=1 := by simp [r,nsmul_eq_mul,hn']
    have H := ENNReal.lintegral_prod_norm_pow_le (μ:=μ) (s:=Finset.univ)
      (f:=fun i s => (N (j i) s)^(n:ℝ)) (fun i _ => ((hN _).pow_const _).aemeasurable) hp (fun _ _ => hr)
    simp only [ENNReal.rpow_natCast] at H
    simp_rw [root] at H
    apply H.trans
    calc _ ≤ ∏ i,(M*B (j i)^n)^r := Finset.prod_le_prod (fun i _ => ENNReal.rpow_le_rpow (hcell _) hr)
         _ = _ := by simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr,root,prod_mul_distrib];simp [hz]
  have hsum (s : Ω) : (∑' j,w j*N j s)^n = ∑' j : Fin n→ℤ,∏ i,w (j i)*N (j i) s := by
    rw [W8.tsum_tensor_weights n (fun _ j => w j*N j s)];simp
  simp_rw [hsum]
  rw [lintegral_tsum (f:=fun (j : Fin n→ℤ) (s : Ω) => ∏ i,w (j i)*N (j i) s) (fun j => (Finset.measurable_prod _ (fun i _ => measurable_const.mul (hN (j i)))).aemeasurable)]
  calc _ ≤ ∑' j : Fin n→ℤ, M*(∏ i,w (j i)*B (j i)) := by
         apply ENNReal.tsum_le_tsum;intro j
         simp only [prod_mul_distrib]
         rw [lintegral_const_mul _ (f:=fun s => ∏ i,N (j i) s) (Finset.measurable_prod _ (fun i _ => hN (j i)))]
         calc _ ≤ (∏ i,w (j i))*(M*∏ i,B (j i)) := mul_le_mul_right (hprod j) _
              _ = _ := by ac_rfl
       _ = _ := by rw [ENNReal.tsum_mul_left,W8.tsum_tensor_weights n (fun _ j => w j*B j)];simp

private def W (j : ℤ) := tailWeight j/(1+|(j:ℝ)|)

private theorem W_nonneg (j : ℤ) : 0≤W j := by unfold W tailWeight;positivity

private theorem on_cell (j : ℤ) (x : ℝ) (hx : x∈Ico (j:ℝ) (j+1)) : polyWeight x≤W j := by
  have hj : |(j:ℝ)| ≤ 1+|x| := by
    apply abs_le.mpr;constructor <;> linarith [hx.1,hx.2,le_abs_self x,neg_le_abs x]
  have hpow := pow_le_pow_left₀ (show 0≤1+|(j:ℝ)| by positivity) (show 1+|(j:ℝ)|≤2*(1+|x|) by linarith [abs_nonneg x]) 4
  unfold polyWeight W tailWeight
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (pow_nonneg (show 0≤1+|(j:ℝ)| by positivity) 3) (abs_nonneg (j:ℝ))]

private theorem scaled_count_eq (h : normalizedCounting) {a : ℝ} (ha : 1≤a) (s : ℝ) (j : ℤ) :
    ((scaledPhysicalCell h a s j).card:ℝ≥0∞)=∑' p : FullSigned,
      (Ico (j:ℝ) (j+1)).indicator (fun _ => (1:ℝ≥0∞)) (a*(fullSignedHeight h p-s)) := by
  classical
  rw [tsum_eq_sum (s:=scaledPhysicalCell h a s j)]
  · rw [Finset.sum_congr rfl (fun p hp => indicator_of_mem ((mem_scaledPhysicalCell h ha s j p).mp hp) (fun _ => (1:ℝ≥0∞)))]
    simp
  · intro p hp;exact indicator_of_notMem ((mem_scaledPhysicalCell h ha s j p).not.mp hp) _

private theorem scaled_count_measurable (h : normalizedCounting) {a : ℝ} (ha : 1≤a) (j : ℤ) :
    Measurable (fun s => ((scaledPhysicalCell h a s j).card:ℝ≥0∞)) := by
  simp_rw [scaled_count_eq h ha]
  apply Measurable.tsum;intro p
  exact (measurable_const.indicator measurableSet_Ico).comp (measurable_const.mul (measurable_const.sub measurable_id))

private theorem physical_weight_le_cells (h : normalizedCounting) (n : ℕ) {T s : ℝ}
    (ha : 1≤Real.log T/(2*Real.pi)) :
    ENNReal.ofReal (physicalWeight h n T s) ≤
    (∑' j,ENNReal.ofReal (W j)*((scaledPhysicalCell h (Real.log T/(2*Real.pi)) s j).card:ℝ≥0∞))^n := by
  let a := Real.log T/(2*Real.pi)
  let x := linearLocation h T s
  have he (p) : x p=a*(fullSignedHeight h p-s) := by dsimp [a,x,linearLocation,physical];ring
  have hlog : 0<Real.log T := by rw [le_div_iff₀ (by positivity)] at ha;linarith [Real.pi_pos]
  rw [physicalWeight,ENNReal.ofReal_pow (tsum_nonneg (fun _ => polyWeight_nonneg _)),ENNReal.ofReal_tsum_of_nonneg (fun _ => polyWeight_nonneg _) (physical_weight_summable h hlog s)]
  gcongr
  simp_rw [scaled_count_eq h ha,←ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum;intro p
  let j := ⌊x p⌋
  have hj : x p∈Ico (j:ℝ) (j+1) := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  apply (ENNReal.ofReal_le_ofReal (on_cell j _ hj)).trans
  apply le_trans _ (ENNReal.le_tsum j)
  rw [←he,indicator_of_mem hj,mul_one]

theorem uniformPhysicalMoment_of_cell_bounds (h : normalizedCounting) {n : ℕ} (hn : 0<n) {K : ℝ} (hK : 0≤K)
    (hc : ∀ᶠ T : ℝ in atTop, ∀ j : ℤ,
      (∫⁻ s in Ioc T (2*T),((scaledPhysicalCell h (Real.log T/(2*Real.pi)) s j).card:ℝ≥0∞)^n) ≤
      ENNReal.ofReal T*(ENNReal.ofReal (K*(1+|(j:ℝ)|)))^n) : UniformPhysicalMoment h n := by
  refine ⟨(K*96)^n,by positivity,?_⟩
  filter_upwards [hc,eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (2*Real.pi)] with T hcell hT hlog
  have hTp : 0<T := by linarith
  let a := Real.log T/(2*Real.pi)
  have ha : 1≤a := (le_div_iff₀ (by positivity)).2 (by linarith)
  let N := fun j s => ((scaledPhysicalCell h a s j).card:ℝ≥0∞)
  let B := fun j : ℤ => ENNReal.ofReal (K*(1+|(j:ℝ)|))
  have H := weighted_moment_sum hn N (scaled_count_measurable h ha) (fun j => ENNReal.ofReal (W j)) B (ENNReal.ofReal T) hcell
  have he (j : ℤ) : ENNReal.ofReal (W j)*B j=ENNReal.ofReal (K*tailWeight j) := by
    rw [show B j = ENNReal.ofReal (K*(1+|(j:ℝ)|)) from rfl,←ENNReal.ofReal_mul (W_nonneg _)]
    congr 1;dsimp [W];field_simp <;> ring
  simp_rw [he] at H
  have h0 (j : ℤ) : 0≤K*tailWeight j := by unfold tailWeight;positivity
  rw [←ENNReal.ofReal_tsum_of_nonneg h0 (tailWeight_summable.mul_left K),tsum_mul_left] at H
  have hh := (lintegral_mono (μ:=volume.restrict (Ioc T (2*T))) (fun s => physical_weight_le_cells h n (s:=s) ha)).trans H
  have hp (s : ℝ) : 0≤physicalWeight h n T s := pow_nonneg (tsum_nonneg fun _ => polyWeight_nonneg _) n
  have hi := (physical_integrable (n:=n) h (0:SchwartzMap (Model.Coordinates n) ℂ) hT).2
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp),
    ←ENNReal.ofReal_pow (mul_nonneg hK (tsum_nonneg fun j => by unfold tailWeight;positivity)),←ENNReal.ofReal_mul hTp.le] at hh
  have hZ : 0≤∑' j,tailWeight j := tsum_nonneg (fun j => by unfold tailWeight;positivity)
  have hR := (ENNReal.ofReal_le_ofReal_iff (show 0≤T*(K*(∑' j,tailWeight j))^n by positivity)).mp hh
  apply (div_le_iff₀ hTp).mpr
  calc _ ≤ T*(K*(∑' j,tailWeight j))^n := hR
       _ ≤ (K*96)^n*T := by rw [mul_comm T];gcongr;exact tailWeight_mass

#print axioms weighted_moment_sum
#print axioms uniformPhysicalMoment_of_cell_bounds
end Work2.Arithmetic
