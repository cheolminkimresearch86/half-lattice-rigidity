module

public import Work2.W9PhysicalTuples

@[expose] public section

/-! Integration of the nonlinear coordinate estimate, change of measure and
dyadic telescoping for the actual two-sided occurrence statistics. The sole
extra quantitative input here is the uniform physical weighted cell moment. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Work2.Arithmetic
open Model W10

def physicalMeanWeight (h : normalizedCounting) (n : ℕ) (T : ℝ) :=
  (∫ s in Ioc T (2*T),physicalWeight h n T s)/T

def UniformPhysicalMoment (h : normalizedCounting) (n : ℕ) : Prop :=
  ∃ B : ℝ,0≤B ∧ ∀ᶠ T : ℝ in atTop,physicalMeanWeight h n T≤B

theorem physical_dyadic_error {n : ℕ} (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (F : SchwartzMap (Coordinates n) ℂ) :
    ∃ D : ℝ,0≤D ∧ ∀ T : ℝ,4*Real.pi≤T → 7≤Real.log T →
      ‖dyadicAverage (signedTuple h F) T - physicalTest h F T‖ ≤
       D*physicalMeanWeight h n T/Real.log T := by
  obtain ⟨K,hK,hE⟩ := tuple_unfolding_error h F
  obtain ⟨J,hJ,hF⟩ := schwartz_product_decay F 4
  refine ⟨J+2*K,by positivity,?_⟩
  intro T hT hl
  have ht : 1<T := by linarith [Real.pi_gt_three]
  have hp : 0<T := by linarith
  have hlog : 0<Real.log T := by linarith
  let P := physicalTuple h F T
  let Z := fun s => signedTuple h F (phi s)
  let W := physicalWeight h n T
  let I := Ioc T (2*T)
  have H := physical_integrable h F ht
  have hP : IntegrableOn P I := H.1
  have hW : IntegrableOn W I := H.2
  have hZ : IntegrableOn Z I := dyadic_signed_height_integrable h hg F ht.le
  have hw (s : ℝ) : 0≤W s := pow_nonneg (tsum_nonneg fun _ => polyWeight_nonneg _) n
  have E (s) (hs : s∈I) : ‖Z s-P s‖ ≤ K/Real.log T * W s := hE T s hT hl ⟨hs.1.le,hs.2⟩
  have hsmall : K/Real.log T ≤ K := (div_le_iff₀ hlog).mpr (by nlinarith [mul_nonneg hK (show 0≤Real.log T-1 by linarith)])
  have hZnorm (s) (hs : s∈I) : ‖Z s‖≤(J+K)*W s := by
    have hstat := (all_tuple_bound _ F hJ hF (physical_weight_summable h hlog s)).2
    have hh : ‖P s‖≤J*W s := hstat
    have hd := (E s hs).trans (mul_le_mul_of_nonneg_right hsmall (hw s))
    calc _ ≤ ‖Z s-P s‖+‖P s‖ := by convert norm_add_le (Z s-P s) (P s) using 1 <;> simp
         _ ≤ _ := by linarith
  have ha := integral_mono_ae (hZ.sub hP).norm (hW.const_mul (K/Real.log T))
    ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono E)
  have hb := integral_mono_ae hZ.norm (hW.const_mul (J+K))
    ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono hZnorm)
  rw [integral_const_mul] at ha hb
  have herr : ‖(∫ s in I,Z s)/(T:ℂ)-physicalTest h F T‖≤(K/Real.log T)*physicalMeanWeight h n T := by
    unfold physicalTest
    change ‖(∫ s in I,Z s)/(T:ℂ)-(∫ s in I,P s)/(T:ℂ)‖≤_
    rw [←sub_div,←integral_sub hZ hP,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    apply (div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans ha) hp.le).trans_eq
    dsimp [physicalMeanWeight,W,I];ring
  have hh := dyadic_signed_height_error h hg F ht
  have hx : ‖dyadicAverage (signedTuple h F) T-(∫ s in I,Z s)/(T:ℂ)‖≤
      (J+K)*physicalMeanWeight h n T/Real.log T := by
    apply hh.trans
    apply div_le_div_of_nonneg_right _ hlog.le
    apply (div_le_div_of_nonneg_right hb hp.le).trans_eq
    dsimp [physicalMeanWeight,W,I];ring
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((∫ s in I,Z s)/(T:ℂ)) _).trans
  calc _ ≤ (J+K)*physicalMeanWeight h n T/Real.log T+(K/Real.log T)*physicalMeanWeight h n T := add_le_add hx herr
       _ = _ := by ring

theorem signed_limit_of_physical {n : ℕ} (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (F : SchwartzMap (Coordinates n) ℂ) (hm : UniformPhysicalMoment h n) {z : ℂ}
    (ht : Tendsto (physicalTest h F) atTop (𝓝 z)) : Tendsto (signedTest h F) atTop (𝓝 z) := by
  obtain ⟨D,hD,hd⟩ := physical_dyadic_error h hg F
  obtain ⟨B,hB,hb⟩ := hm
  have hrate : Tendsto (fun T : ℝ => D*B/Real.log T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have H : Tendsto (fun T => dyadicAverage (signedTuple h F) T-physicalTest h F T) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hrate
    filter_upwards [hb,eventually_ge_atTop (4*Real.pi),Real.tendsto_log_atTop.eventually_ge_atTop 7] with T hB hT hl
    exact (hd T hT hl).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB hD) (by linarith))
  apply signed_limit_of_dyadic h hg F
  simpa only [sub_add_cancel,zero_add] using H.add ht

#print axioms physical_dyadic_error
#print axioms signed_limit_of_physical
end Work2.Arithmetic
