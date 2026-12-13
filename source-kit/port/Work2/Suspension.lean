module

public import Mathlib.Algebra.Order.Interval.Set.Group

public import Work2.Occurrences
public import Work2.Sharpness
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic

@[expose] public section

/-! Suspending a stationary sequence by an independent uniform phase.
The parameter z is twice the physical phase, so that the fundamental period is one. -/
noncomputable section
open MeasureTheory Set
namespace Work2.Suspension
open Model

def point (z : ℝ) (j : ℤ) : ℝ := (z + j) / 2
private theorem point_injective (z : ℝ) : Function.Injective (point z) := by
  intro i j h
  have hh : (i : ℝ) = j := by dsimp [point] at h; linarith
  exact_mod_cast hh

def config (z : ℝ) (N : ℤ → ℕ) : Config where
  mult := Function.extend (point z) N (fun _ => 0)
  locallyFinite a b := by
    apply ((Set.finite_Icc (⌊2*a-z⌋ : ℤ) ⌈2*b-z⌉).image (point z)).subset
    rintro x ⟨hx, hnon⟩
    have hex : ∃ j, point z j = x := by
      by_contra h
      exact hnon (Function.extend_apply' N _ _ h)
    obtain ⟨j, rfl⟩ := hex
    refine ⟨j, ⟨?_, ?_⟩, rfl⟩
    · have ht := Int.floor_le (2*a-z)
      have hj := hx.1
      dsimp [point] at hj
      exact_mod_cast (show (⌊2*a-z⌋ : ℝ) ≤ (j:ℝ) by linarith)
    · have ht := Int.le_ceil (2*b-z)
      have hj := hx.2
      dsimp [point] at hj
      exact_mod_cast (show (j:ℝ) ≤ (⌈2*b-z⌉ : ℝ) by linarith)

@[simp] theorem config_at (z : ℝ) (N : ℤ → ℕ) (j : ℤ) :
    (config z N).mult (point z j) = N j := (point_injective z).extend_apply N (fun _ => 0) j

private theorem config_off (z : ℝ) (N : ℤ → ℕ) {x : ℝ} (h : x ∉ Set.range (point z)) :
    (config z N).mult x = 0 := Function.extend_apply' N (fun _ => 0) x h

theorem config_count (z : ℝ) (N : ℤ → ℕ) (s : Set ℝ) :
    (config z N).count s = ∑' j : ℤ, s.indicator (fun _ => (N j : ENNReal)) (point z j) := by
  classical
  let f := fun x => if x ∈ s then ((config z N).mult x : ENNReal) else 0
  have hf : Function.support f ⊆ range (point z) := by
    intro x hx
    by_contra h
    exact hx (by simp [f, config_off z N h])
  change ∑' x, f x = _
  rw [← (point_injective z).tsum_eq hf]
  apply tsum_congr
  intro j
  simp [f, Set.indicator]

theorem measurable_config : Measurable (fun a : ℝ × (ℤ → ℕ) => config a.1 a.2) := by
  apply (Config.measurable_iff_countingMeasure _).mpr
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Config.countingMeasure_apply _ hs, config_count]
  apply Measurable.tsum
  intro j
  simp only [Set.indicator]
  apply Measurable.ite
  · exact hs.preimage (by unfold point; fun_prop)
  · exact (measurable_of_countable (fun n : ℕ => (n:ENNReal))).comp ((measurable_pi_apply j).comp measurable_snd)
  · exact measurable_const

theorem lattice_supported (z : ℝ) (N : ℤ → ℕ) : (config z N).LatticeSupported := by
  classical
  refine ⟨Int.fract z/2, ⟨div_nonneg (Int.fract_nonneg _) (by norm_num), by linarith [Int.fract_lt_one z]⟩, ?_⟩
  intro x hx
  by_contra! h
  apply hx
  apply config_off
  rintro ⟨j,rfl⟩
  apply h (⌊z⌋+j)
  dsimp only [point]
  rw [Int.cast_add]
  linarith [Int.floor_add_fract z]

theorem config_translate (z t : ℝ) (N : ℤ → ℕ) :
    (config z N).translate t = config (z+2*t) N := by
  apply Config.countingMeasure_injective
  ext s hs
  rw [Config.countingMeasure_apply _ hs, Config.countingMeasure_apply _ hs,
    Config.count_translate, config_count, config_count]
  apply tsum_congr
  intro j
  have h : point z j + t = point (z + 2*t) j := by dsimp [point]; ring
  classical
  change (if point z j + t ∈ s then (N j : ENNReal) else 0) = _
  rw [h]; rfl

theorem config_next (z : ℝ) (N : ℤ → ℕ) :
    config (z+1) N = config z (fun j => N (j-1)) := by
  apply Config.countingMeasure_injective
  ext s hs
  simp only [Config.countingMeasure_apply _ hs, config_count]
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq
    (fun j => s.indicator (fun _ => (N (j-1) : ENNReal)) (point z j))]
  apply tsum_congr
  intro j
  have h : point (z+1) j = point z (j+1) := by dsimp [point]; push_cast; ring
  simp [h]

def phaseLaw : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsProbabilityMeasure phaseLaw := ⟨by simp [phaseLaw, Real.volume_Ioc]⟩

def suspendedSource (μ : Measure (ℤ → ℕ)) := phaseLaw.prod μ

private def eventMass (μ : Measure (ℤ → ℕ)) (A : Set Config) (z : ℝ) := μ (config z ⁻¹' A)

private theorem measurable_eventMass (μ : Measure (ℤ → ℕ)) [IsProbabilityMeasure μ] {A : Set Config}
    (hA : MeasurableSet A) : Measurable (eventMass μ A) :=
  measurable_measure_prodMk_left (ν := μ) (hA.preimage measurable_config)

private theorem periodic_eventMass (μ : Measure (ℤ → ℕ)) [IsProbabilityMeasure μ]
    (hm : MeasurePreserving (fun N : ℤ → ℕ => fun j => N (j-1)) μ μ)
    {A : Set Config} (hA : MeasurableSet A) : Function.Periodic (eventMass μ A) 1 := by
  intro z
  have hc : Measurable (config z) := measurable_config.comp (measurable_const.prodMk measurable_id)
  calc
    eventMass μ A (z+1) = μ ((fun N : ℤ → ℕ => fun j => N (j-1)) ⁻¹' (config z ⁻¹' A)) := by
      apply congrArg μ
      ext N
      exact (congrArg (· ∈ A) (config_next z N)).to_iff
    _ = eventMass μ A z := hm.measure_preimage (hA.preimage hc).nullMeasurableSet

private theorem periodic_unit_lintegral {f : ℝ → ENNReal} (hf : Function.Periodic f 1)
    (hfm : Measurable f) (a : ℝ) :
    ∫⁻ z, f (z+a) ∂phaseLaw = ∫⁻ z, f z ∂phaseLaw := by
  letI : VAddInvariantMeasure (AddSubgroup.zmultiples (1:ℝ)) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  let mp := measurePreserving_add_right (volume : Measure ℝ) a
  have h := mp.setLIntegral_comp_preimage measurableSet_Ioc (s := Ioc a (a+1)) hfm
  have he : (fun z : ℝ => z+a) ⁻¹' Ioc a (a+1) = Ioc 0 1 := by
    ext z
    simp only [mem_preimage, mem_Ioc]
    constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith
  change ∫⁻ z in Ioc 0 1, f (z+a) = ∫⁻ z in Ioc 0 1, f z
  nth_rw 1 [← he]
  rw [h]
  simpa only [zero_add] using (isAddFundamentalDomain_Ioc (T:=1) (by norm_num) a volume).setLIntegral_eq
    (isAddFundamentalDomain_Ioc (T:=1) (by norm_num) 0 volume) f hf.map_vadd_zmultiples

theorem real_stationary (μ : Measure (ℤ → ℕ)) [IsProbabilityMeasure μ]
    (hm : MeasurePreserving (fun N : ℤ → ℕ => fun j => N (j-1)) μ μ) :
    Stationary (suspendedSource μ) (fun a => config a.1 a.2) := by
  intro t
  ext A hA
  have ht : Measurable (fun a : ℝ × (ℤ → ℕ) => (config a.1 a.2).translate t) :=
    (Config.measurable_translate t).comp measurable_config
  rw [Measure.map_apply ht hA, Measure.map_apply measurable_config hA,
    suspendedSource, Measure.prod_apply (hA.preimage ht),
    Measure.prod_apply (hA.preimage measurable_config)]
  convert periodic_unit_lintegral (periodic_eventMass μ hm hA) (measurable_eventMass μ hA) (2*t)
    using 1
  · apply lintegral_congr
    intro z
    apply congrArg μ
    ext N
    exact (congrArg (· ∈ A) (config_translate z t N)).to_iff
  · rfl

theorem sharpness_real_stationary :
    Stationary (suspendedSource Sharpness.latticeLaw) (fun a => config a.1 a.2) := by
  apply real_stationary
  simpa [sub_eq_add_neg] using Sharpness.latticeLaw_shift (-1)


private theorem mean_lintegral (j : ℤ) :
    ∫⁻ N, (N j : ENNReal) ∂Sharpness.latticeLaw = 1/2 := by
  let μ := Sharpness.latticeLaw
  have he : Measurable (fun N : ℤ → ℕ => (N 0 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_pi_apply 0)
  have h := Sharpness.occupation_mean
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun _ => Nat.cast_nonneg _))
    he.aestronglyMeasurable] at h
  simp only [ENNReal.ofReal_natCast] at h
  have ht : (∫⁻ N, (N 0 : ENNReal) ∂μ) ≠ ⊤ := by
    intro ht
    change (∫⁻ N, (N 0 : ENNReal) ∂μ).toReal = 1/2 at h
    rw [ht] at h
    norm_num at h
  have h0 : ∫⁻ N, (N 0 : ENNReal) ∂μ = 1/2 := by
    apply (ENNReal.toReal_eq_toReal_iff' ht (by norm_num [ENNReal.inv_ne_top, div_eq_mul_inv])).mp
    simpa using h
  have hm := (Sharpness.latticeLaw_shift j).lintegral_comp
    ((measurable_of_countable (fun n : ℕ => (n : ENNReal))).comp (measurable_pi_apply (X:=fun _:ℤ => ℕ) 0))
  simpa [μ] using hm.trans h0

private theorem window_sum (a b : ℝ) :
    ∑' j : ℤ, ∫⁻ z, (Ico a b).indicator (fun _ => (1:ENNReal)) (point z j) ∂phaseLaw =
      volume (Ico (2*a) (2*b)) := by
  let F : ℝ → ENNReal := (Ico (2*a) (2*b)).indicator (fun _ => 1)
  have hm : Measurable F := measurable_const.indicator measurableSet_Ico
  let interval (j : ℤ) := Ioc (j:ℝ) (j+1)
  have hj (j : ℤ) : (∫⁻ z, (Ico a b).indicator (fun _ => (1:ENNReal)) (point z j) ∂phaseLaw) =
      ∫⁻ u in interval j, F u := by
    have hp (z : ℝ) : point z j ∈ Ico a b ↔ z+j ∈ Ico (2*a) (2*b) := by
      simp only [point, mem_Ico]
      constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
    have he : (fun z : ℝ => z + j) ⁻¹' interval j = Ioc 0 1 := by
      ext z
      simp only [interval, mem_preimage, mem_Ioc]
      constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
    calc
      _ = ∫⁻ z in Ioc 0 1, F (z+j) := by
        apply lintegral_congr
        intro z
        by_cases h : point z j ∈ Ico a b <;> simp [F, h, (hp z).mp, (hp z).not.mp, *]
      _ = _ := by
        rw [← he]
        exact (measurePreserving_add_right (volume : Measure ℝ) j).setLIntegral_comp_preimage
          measurableSet_Ioc hm
  simp_rw [hj]
  rw [← lintegral_iUnion (fun j => measurableSet_Ioc) (Set.pairwise_disjoint_Ioc_intCast ℝ)]
  simp [iUnion_Ioc_intCast, F, lintegral_indicator measurableSet_Ico, setLIntegral_const]

private theorem expected_count (a b : ℝ) :
    (∫⁻ x : ℝ × (ℤ → ℕ), (config x.1 x.2).count (Ico a b) ∂suspendedSource Sharpness.latticeLaw) =
      (1/2 : ENNReal) * volume (Ico (2*a) (2*b)) := by
  let μ := Sharpness.latticeLaw
  have meas : Measurable (fun x : ℝ × (ℤ → ℕ) => (config x.1 x.2).count (Ico a b)) :=
    (Config.measurable_count measurableSet_Ico).comp measurable_config
  rw [suspendedSource, lintegral_prod _ meas.aemeasurable]
  have hinner (z : ℝ) :
      (∫⁻ N, (config z N).count (Ico a b) ∂μ) =
        ∑' j : ℤ, (1/2 : ENNReal) * (Ico a b).indicator (fun _ => 1) (point z j) := by
    simp_rw [config_count]
    rw [lintegral_tsum]
    · apply tsum_congr
      intro j
      by_cases h : point z j ∈ Ico a b <;> simp [h, μ, mean_lintegral]
    · intro j
      by_cases h : point z j ∈ Ico a b
      · simpa [h, Function.comp_def] using ((measurable_of_countable (fun n : ℕ => (n : ENNReal))).comp
          (measurable_pi_apply (X:=fun _:ℤ => ℕ) j)).aemeasurable
      · simp [h]
  change (∫⁻ z, ∫⁻ N, (config z N).count (Ico a b) ∂μ ∂phaseLaw) = _
  simp_rw [hinner]
  have hm (j : ℤ) : Measurable (fun z => (Ico a b).indicator (fun _ => (1:ENNReal)) (point z j)) :=
    (measurable_const.indicator measurableSet_Ico).comp (by unfold point; fun_prop)
  have hm2 (j : ℤ) : Measurable (fun z => (1/2 : ENNReal) * (Ico a b).indicator (fun _ => 1) (point z j)) := measurable_const.mul (hm j)
  rw [lintegral_tsum (fun j => (hm2 j).aemeasurable)]
  simp_rw [lintegral_const_mul _ (hm _)]
  rw [ENNReal.tsum_mul_left, window_sum]

theorem sharpness_unit_intensity :
    UnitIntensity (suspendedSource Sharpness.latticeLaw) (fun x => config x.1 x.2) := by
  intro a b hab
  have hn (x : ℝ × (ℤ → ℕ)) : (config x.1 x.2).count (Ico a b) ≠ ⊤ := by
    have h := (config x.1 x.2).count_Icc_ne_top a b
    apply ne_top_of_le_ne_top h
    rw [← Config.countingMeasure_apply _ measurableSet_Ico, ← Config.countingMeasure_apply _ measurableSet_Icc]
    exact measure_mono Ico_subset_Icc_self
  change (∫ x : ℝ × (ℤ → ℕ), ((config x.1 x.2).count (Ico a b)).toReal ∂suspendedSource Sharpness.latticeLaw) = _
  have meas : Measurable (fun x : ℝ × (ℤ → ℕ) => ((config x.1 x.2).count (Ico a b)).toReal) :=
    ((Config.measurable_count measurableSet_Ico).comp measurable_config).ennreal_toReal
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
    meas.aestronglyMeasurable]
  simp only [Config.realCount, ENNReal.ofReal_toReal (hn _)]
  rw [expected_count, Real.volume_Ico, ENNReal.toReal_mul]
  norm_num [ENNReal.toReal_ofReal (show 0 ≤ 2*b-2*a by linarith)]
  ring
instance (μ : Measure (ℤ → ℕ)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (suspendedSource μ) := by unfold suspendedSource; infer_instance

private def indexWindow (a b : ℝ) : Finset ℤ := Finset.Icc ⌊2*a-1⌋ ⌈2*b⌉

private theorem realCount_bound (z a b : ℝ) (hz : z ∈ Ioc 0 1) (N : ℤ → ℕ) (hN : ∀ j, N j ≤ 2) :
    (config z N).realCount (Icc a b) ≤ 2 * (indexWindow a b).card := by
  have hi (j : ℤ) (hj : point z j ∈ Icc a b) : j ∈ indexWindow a b := by
    apply Finset.mem_Icc.mpr
    obtain ⟨h1,h2⟩ := hj
    dsimp [point] at h1 h2
    constructor
    · exact_mod_cast (show (⌊2*a-1⌋ : ℝ) ≤ (j : ℝ) by linarith [hz.2, Int.floor_le (2*a-1)])
    · exact_mod_cast (show (j : ℝ) ≤ (⌈2*b⌉ : ℝ) by linarith [hz.1, Int.le_ceil (2*b)])
  have hc : (config z N).count (Icc a b) ≤ ∑ j ∈ indexWindow a b, (2 : ENNReal) := by
    rw [config_count, tsum_eq_sum (s := indexWindow a b)]
    · apply Finset.sum_le_sum
      intro j hj
      by_cases h : point z j ∈ Icc a b
      · simpa [h] using (show (N j : ENNReal) ≤ 2 by exact_mod_cast hN j)
      · simp [h]
    · intro j hj
      exact if_neg (fun hm => hj (hi j hm))
  have ht : (∑ _j ∈ indexWindow a b, (2 : ENNReal)) ≠ ⊤ := ENNReal.sum_ne_top.mpr (by simp)
  simpa [Config.realCount, ENNReal.toReal_mul, mul_comm] using ENNReal.toReal_mono ht hc

theorem sharpness_local_moments (k : ℕ) :
    LocalMoment (suspendedSource Sharpness.latticeLaw) (fun a => config a.1 a.2) k := by
  intro a b
  let μ := suspendedSource Sharpness.latticeLaw
  have hph : ∀ᵐ x : ℝ × (ℤ → ℕ) ∂μ, x.1 ∈ Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem measurableSet_Ioc)
  have hoc : ∀ᵐ x : ℝ × (ℤ → ℕ) ∂μ, ∀ j, x.2 j ≤ 2 :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae Sharpness.lattice_sites_bounded
  have hm : Measurable (fun x : ℝ × (ℤ → ℕ) => ((config x.1 x.2).realCount (Icc a b))^k) :=
    (((Config.measurable_count measurableSet_Icc).comp measurable_config).ennreal_toReal).pow_const _
  refine (integrable_const (μ:=μ) ((2 * (indexWindow a b).card : ℝ)^k)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hph, hoc] with x hph hoc
  have hb := realCount_bound x.1 a b hph x.2 hoc
  simpa only [Config.realCount, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ENNReal.toReal_nonneg k)] using
    pow_le_pow_left₀ ENNReal.toReal_nonneg hb k

theorem double_witness :
    (suspendedSource Sharpness.latticeLaw) {a | (config a.1 a.2).mult (point a.1 0) = 2} = 1/64 := by
  have h : {a : ℝ × (ℤ → ℕ) | (config a.1 a.2).mult (point a.1 0) = 2} =
      univ ×ˢ {N | N 0 = 2} := by ext a; simp
  rw [h, suspendedSource, Measure.prod_prod, measure_univ, one_mul, Sharpness.double_at_zero]

end Work2.Suspension
namespace Work2.Sharpness

theorem sample_has_double (a : SampleSpace) : (∃ j, sample a j = 2) ↔ a.2.2 = Sum.inl 0 := by
  obtain ⟨u,p,c⟩ := a
  cases c with
  | inl i =>
    by_cases h : i=0
    · subst i
      simp only [Sum.inl.injEq, iff_true]
      by_cases h0 : u 0 = 0
      · refine ⟨p.val, ?_⟩
        simp [sample, readSite, h0]
      · have h1 : u 0 = 1 := by have hh := (u 0).isLt; apply Fin.ext; omega
        refine ⟨(p.val : ℤ) + 2, ?_⟩
        norm_num [sample, readSite, h1]
    · simp only [Sum.inl.injEq, h, iff_false, not_exists]
      intro j
      simp only [sample, readSite, if_neg h]
      split_ifs <;> decide
  | inr n =>
    simp only [Sum.inr_ne_inl, iff_false, not_exists]
    intro j
    simp only [sample, readSite]
    split_ifs <;> decide

theorem chance_any_double : latticeLaw {N | ∃ j, N j = 2} = 1/16 := by
  have hm : MeasurableSet {N : ℤ → ℕ | ∃ j, N j = 2} := by
    simp only [Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro j
    exact (measurableSet_singleton (2:ℕ)).preimage (measurable_pi_apply (X:=fun _:ℤ=>ℕ) j)
  rw [latticeLaw, Measure.map_apply measurable_sample hm]
  have h : sample ⁻¹' {N | ∃ j, N j = 2} = (univ : Set Coins) ×ˢ
      ((univ : Set (Fin 4)) ×ˢ {Sum.inl (0 : Fin 3)}) := by
    ext a
    simpa only [mem_preimage, mem_setOf_eq, mem_prod, mem_univ, true_and, mem_singleton_iff]
      using sample_has_double a
  rw [h, sourceLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
    one_mul, one_mul, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change ENNReal.ofReal (selectionWeight (Sum.inl 0)) = _
  norm_num [selectionWeight, show (0:Fin 3) ≠ 1 by decide, ENNReal.ofReal_div_of_pos]

end Work2.Sharpness
namespace Work2.Suspension
open Model

theorem suspended_has_double_probability :
    suspendedSource Sharpness.latticeLaw {a | ∃ x, (config a.1 a.2).mult x = 2} = 1/16 := by
  have h : {a : ℝ × (ℤ → ℕ) | ∃ x, (config a.1 a.2).mult x = 2} =
      (univ : Set ℝ) ×ˢ {N | ∃ j, N j = 2} := by
    ext ⟨z,N⟩
    simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx⟩
      have hr : x ∈ range (point z) := by
        by_contra hr
        have hv : (config z N).mult x = 0 := Function.extend_apply' N (fun _ => 0) x hr
        omega
      obtain ⟨j,rfl⟩ := hr
      exact ⟨j, by simpa using hx⟩
    · rintro ⟨j,hj⟩
      exact ⟨point z j, by simpa using hj⟩
  rw [h, suspendedSource, Measure.prod_prod, measure_univ, one_mul, Sharpness.chance_any_double]

end Work2.Suspension
