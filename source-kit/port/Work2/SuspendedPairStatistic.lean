module

public import Mathlib.Algebra.Order.Interval.Set.Group

public import Work2.SuspendedOccupation
public import Work2.PairMarginal
public import Work2.PairPatterns
public import Work2.CardinalLimit

@[expose] public section

/-! Integrate every physical pair test in the suspended mixture. The fair
phase tiles the real line once per gap, without restricting the test to a
product in the anchor and gap variables. -/
noncomputable section
open MeasureTheory SchwartzMap Set Filter
namespace Work2.Suspension
open Model
local notation "Q" => (Sharpness.latticeLaw)
local notation "P" => (suspendedSource Q)
private def gapWeight (z : ℝ) (i j : ℤ) (F : SchwartzMap (Coordinates 2) ℂ) :=
  F (pairChart (point z i,(j:ℝ)/2))
private def term (F : SchwartzMap (Coordinates 2) ℂ) (q : ℤ × ℤ) (a : ℝ × (ℤ → ℕ)) : ℂ :=
  gapWeight a.1 q.2 q.1 F * ((distinctPairCount a.2 q.2 q.1 : ℕ):ℂ)

private theorem phase_cell : ∀ᵐ z ∂phaseLaw, z ∈ Ico (0:ℝ) 1 := by
  rw [phaseLaw,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,Measure.restrict_congr_set Ioo_ae_eq_Ico]
  exact ae_restrict_mem measurableSet_Ico

private theorem ae_term_sum (F : SchwartzMap (Coordinates 2) ℂ) :
    ∀ᵐ a ∂P, HasSum (fun q => term F q a) ((config a.1 a.2).factorialSum F) := by
  have hph : ∀ᵐ a ∂P, a.1 ∈ Ico (0:ℝ) 1 := Measure.quasiMeasurePreserving_fst.tendsto_ae phase_cell
  filter_upwards [hph, ae_summable_factorials measurable_config sharpness_unit_intensity] with a ha hsum
  have hθ : a.1/2 ∈ Ico (0:ℝ) (1/2) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hh := Config.hasSum_factorialSum_lattice (config a.1 a.2) hθ (config_on_lattice _ _) F (hsum _ F)
  convert pairSites.hasSum_iff.mpr hh using 1
  funext q
  change _ = patternMultiplicity (config a.1 a.2).occupation (pairSites q) • F _
  rw [config_occupation ha,multiplicity_pair,nsmul_eq_mul,mul_comm]
  unfold term gapWeight
  congr 2
  funext i
  fin_cases i <;> simp [pairSites,point] <;> ring

/-- The uniform phase integral over all anchors recovers twice Lebesgue measure. -/
theorem sum_phase_tiles (g : ℝ → ℂ) (hg : Integrable g) :
    HasSum (fun i : ℤ => ∫ z, g (point z i) ∂phaseLaw) (2 * ∫ t, g t) := by
  let G := fun x : ℝ => g (x/2)
  have hi : Integrable G := hg.comp_div (by norm_num)
  let cell := fun i : ℤ => Ioc (i:ℝ) (i+1)
  have hc (i : ℤ) : (∫ z, g (point z i) ∂phaseLaw) = ∫ x in cell i, G x := by
    have H := intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=1) G (i:ℝ)
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
      intervalIntegral.integral_of_le (by linarith : 0+(i:ℝ)≤1+i),zero_add,add_comm 1] at H
    exact H
  have hall : (⋃ i : ℤ, cell i) = univ := iUnion_Ioc_intCast ℝ
  have hi' : IntegrableOn G (⋃ i : ℤ, cell i) := hi.integrableOn
  have hs := hasSum_integral_iUnion (fun i : ℤ => (measurableSet_Ioc : MeasurableSet (cell i)))
    (Set.pairwise_disjoint_Ioc_intCast ℝ) hi'
  rw [hall,setIntegral_univ] at hs
  simp_rw [hc]
  convert hs using 1
  dsimp only [G]
  rw [Measure.integral_comp_div]
  norm_num [Complex.real_smul]

private abbrev weight (i : ℤ) : ℝ := 1/(1+|(i:ℝ)/2|)^2

private theorem point_decay (z : ℝ) (hz : z ∈ Ico (0:ℝ) 1) (i : ℤ) :
    (1+‖point z i‖)^(-(2:ℝ)) ≤ 4 * weight i := by
  have ha : |(i:ℝ)/2| ≤ |point z i|+1 := by
    apply abs_le.mpr
    constructor <;> dsimp only [point] <;>
      linarith [hz.1,hz.2,neg_abs_le ((z+i)/2),le_abs_self ((z+i)/2)]
  rw [Real.norm_eq_abs, Real.rpow_neg (by positivity),Real.rpow_two, ← one_div]
  dsimp [weight]
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|(i:ℝ)/2|) (by linarith [abs_nonneg (point z i)] :
    1+|(i:ℝ)/2| ≤ 2*(1+|point z i|)) 2
  nlinarith

private def originalSites : ℤ × ℤ ≃ ℤ × ℤ where
  toFun q := (q.2,q.2+q.1)
  invFun q := (q.2-q.1,q.1)
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp

private theorem measurable_distinct (i j : ℤ) : Measurable (fun N : ℤ → ℕ => distinctPairCount N i j) := by
  by_cases h : j=0
  · simp only [distinctPairCount,h,ite_true,ite_false]
    exact (measurable_of_countable falling2).comp (measurable_pi_apply i)
  · simp only [distinctPairCount,h,ite_true,ite_false]
    exact (measurable_pi_apply i).mul (measurable_pi_apply (i+j))

private theorem gap_chart (z : ℝ) (q : ℤ × ℤ) :
    pairChart (point z q.2,(q.1:ℝ)/2) = ![point z q.2,point z (q.2+q.1)] := by
  funext i; fin_cases i <;> simp [point] <;> ring

private theorem term_meas (F : SchwartzMap (Coordinates 2) ℂ) (q : ℤ × ℤ) : Measurable (term F q) := by
  apply Measurable.mul
  · change Measurable (fun a : ℝ × (ℤ → ℕ) => F (pairChart (point a.1 q.2,(q.1:ℝ)/2)))
    simp_rw [gap_chart]
    apply F.continuous.measurable.comp
    apply measurable_pi_lambda
    intro i; fin_cases i <;> simp [point] <;> fun_prop
  · exact (measurable_of_countable (fun n : ℕ => (n:ℂ))).comp ((measurable_distinct _ _).comp measurable_snd)

private theorem bounded_counts (i j : ℤ) (N : ℤ → ℕ) (hN : ∀ i, N i ≤ 2) :
    distinctPairCount N i j ≤ 4 := by
  by_cases h : j=0
  · simp only [distinctPairCount,if_pos h,falling2]
    exact (Nat.mul_le_mul (hN i) ((Nat.sub_le _ _).trans (hN i)))
  · exact (if_neg h : distinctPairCount N i j = _).le.trans (Nat.mul_le_mul (hN i) (hN (i+j)))

private theorem integration_majorant (F : SchwartzMap (Coordinates 2) ℂ) :
    ∃ A : ℤ × ℤ → ℝ, Summable A ∧ ∀ q, ∀ᵐ a ∂P, ‖term F q a‖ ≤ A q := by
  obtain ⟨K,hK,h⟩ := schwartz_product_decay F 2
  let A := fun q : ℤ × ℤ => (64*K)*(weight q.2 * weight (q.2+q.1))
  have hW : Summable weight := summable_cardinalMajorant
  have hp := hW.mul_of_nonneg hW (fun i => by dsimp [weight]; positivity) (fun i => by dsimp [weight]; positivity)
  refine ⟨A, (hp.comp_injective originalSites.injective).mul_left _, ?_⟩
  intro q
  have ho : ∀ᵐ a ∂P, ∀ j, a.2 j ≤ 2 := Measure.quasiMeasurePreserving_snd.tendsto_ae Sharpness.lattice_sites_bounded
  have hz : ∀ᵐ a ∂P, a.1 ∈ Ico (0:ℝ) 1 := Measure.quasiMeasurePreserving_fst.tendsto_ae phase_cell
  filter_upwards [ho,hz] with a ha haz
  have hpt := h ![point a.1 q.2,point a.1 (q.2+q.1)]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,Matrix.head_cons,Nat.cast_ofNat] at hpt
  have hn : (distinctPairCount a.2 q.2 q.1 : ℝ) ≤ 4 := by exact_mod_cast bounded_counts _ _ _ ha
  simp only [term,gapWeight,norm_mul,Complex.norm_natCast,gap_chart]
  calc
    _ ≤ (K*((4*weight q.2)*(4*weight (q.2+q.1))))*4 := by
      apply mul_le_mul _ hn (by positivity) (by dsimp [weight]; positivity)
      exact hpt.trans (mul_le_mul_of_nonneg_left (mul_le_mul (point_decay _ haz _)
        (point_decay _ haz _) (by positivity) (by dsimp [weight]; positivity)) hK)
    _ = _ := by dsimp only [A]; ring

theorem suspended_pair_statistic (F : SchwartzMap (Coordinates 2) ℂ) :
    (∫ a, (config a.1 a.2).factorialSum F ∂P) =
      ∑' j : ℤ, (2 * ((∫ N, (distinctPairCount N 0 j : ℝ) ∂Q : ℝ):ℂ)) * marginalTest F ((j:ℝ)/2) := by
  obtain ⟨A,hA,hb⟩ := integration_majorant F
  have hi (q) : Integrable (term F q) P := (integrable_const (A q)).mono'
    (term_meas _ _).aestronglyMeasurable (hb q)
  have hsum : Summable (fun q => ∫ a, ‖term F q a‖ ∂P) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _ hA
    intro q
    exact (integral_mono_ae (hi q).norm (integrable_const _) (hb q)).trans_eq (by simp)
  have he (i j : ℤ) : (∫ N, (distinctPairCount N i j : ℂ) ∂Q) =
      ((∫ N, (distinctPairCount N 0 j : ℝ) ∂Q : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    let H := fun N : ℤ → ℕ => (distinctPairCount N 0 j:ℂ)
    have hG : Measurable H := (measurable_of_countable (fun n : ℕ => (n:ℂ))).comp (measurable_distinct 0 j)
    have h := integral_map (μ:=Q) (Sharpness.latticeLaw_shift i).measurable.aemeasurable hG.aestronglyMeasurable
    rw [(Sharpness.latticeLaw_shift i).map_eq] at h
    by_cases hzero : j=0 <;> simpa [H,distinctPairCount,hzero,add_comm j i] using h.symm
  have et (q : ℤ × ℤ) : (∫ a, term F q a ∂P) =
      (∫ z, F (pairChart (point z q.2,(q.1:ℝ)/2)) ∂phaseLaw) * ((∫ N, (distinctPairCount N 0 q.1 : ℝ) ∂Q : ℝ) : ℂ) := by
    change (∫ a, gapWeight a.1 q.2 q.1 F * (distinctPairCount a.2 q.2 q.1 : ℂ) ∂phaseLaw.prod Q) = _
    rw [integral_prod_mul (fun z => gapWeight z q.2 q.1 F) (fun N => (distinctPairCount N q.2 q.1:ℂ)),he]
    rfl
  have hs := hasSum_integral_of_summable_integral_norm hi hsum
  calc
    _ = ∫ a, ∑' q, term F q a ∂P := integral_congr_ae ((ae_term_sum F).mono fun _ h => h.tsum_eq.symm)
    _ = ∑' q, ∫ a, term F q a ∂P := (integral_tsum_of_summable_integral_norm hi hsum).symm
    _ = ∑' j : ℤ, ∑' i : ℤ, ∫ a, term F (j,i) a ∂P := hs.summable.tsum_prod' (fun _ => hs.summable.prod_factor _)
    _ = _ := by
      apply tsum_congr
      intro j
      simp_rw [et,tsum_mul_right]
      have ht := (sum_phase_tiles _ (anchorSection_integrable F ((j:ℝ)/2))).tsum_eq
      rw [ht,marginalTest_apply]; ring

#print axioms sum_phase_tiles
#print axioms suspended_pair_statistic
end Work2.Suspension
