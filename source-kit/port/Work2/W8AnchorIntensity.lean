module

public import Work2.W8AnchorDiagonal

@[expose] public section

noncomputable section
open Set MeasureTheory Classical
open scoped ENNReal
namespace Work2.Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

private def singletonSlot (L : Type*) : (Fin 1 ↪ L) ≃ L where
  toFun v := v 0
  invFun l := ⟨fun _ => l,fun _ _ _ => Subsingleton.elim _ _⟩
  left_inv v := by ext i; exact congrArg v (Subsingleton.elim 0 i)
  right_inv _ := rfl

private theorem firstStrip (hX : Measurable X) {s : Set ℝ} (hs : MeasurableSet s) :
    factorialAnchorLaw P X 0 (s ×ˢ univ) = ∫⁻ ω, (X ω).count s ∂P := by
  rw [factorialAnchorLaw,tupleAnchorLaw_apply hX _ _ (hs.prod MeasurableSet.univ)]
  apply lintegral_congr
  intro ω
  rw [Config.sampleAnchor_apply _ _ _ (hs.prod MeasurableSet.univ),Config.count_eq_labelSum]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← (singletonSlot (X ω).Label).tsum_eq (fun l => s.indicator (fun _ => (1:ℝ≥0∞)) l.1)]
  apply tsum_congr
  intro l
  by_cases h : (l 0).1 ∈ s <;> simp [Set.indicator,anchorChart,Set.mem_prod,singletonSlot,h]

theorem meanMeasure_eq_intensity (hX : Measurable X) (hst : Stationary P X) (hm : LocalMoment P X 1) :
    P.bind (fun ω => (X ω).countingMeasure) = processIntensity P X • volume := by
  letI := tupleAnchorLaw_finiteOnCompacts hX 0 false hm
  letI : IsFiniteMeasureOnCompacts (factorialReduced P X 0) := finiteOnCompacts_unitSlice _
  have hK : Measurable (fun ω => (X ω).countingMeasure) := Config.measurable_countingMeasure.comp hX
  have hh : factorialReduced P X 0 univ = processIntensity P X := by
    rw [factorialReduced,unitSlice_apply _ MeasurableSet.univ,firstStrip hX measurableSet_Ico]
    rfl
  ext s hs
  rw [Measure.bind_apply hs hK.aemeasurable,Measure.smul_apply, smul_eq_mul, mul_comm]
  simp_rw [Config.countingMeasure_apply _ hs]
  rw [← firstStrip hX hs, factorialAnchorLaw_eq_prod hX hst 0 hm, Measure.prod_prod, hh]

theorem processIntensity_ne_top (hm : LocalMoment P X 1) : processIntensity P X ≠ ∞ := by
  apply ne_of_lt
  change (∫⁻ ω, (X ω).count (Ico 0 1) ∂P) < ∞
  refine lt_of_le_of_lt (b := ∫⁻ ω, (X ω).count (Icc 0 1) ∂P) (lintegral_mono fun ω => ?_) ?_
  · exact (show (X ω).count (Ico 0 1) ≤ (X ω).count (Icc 0 1) by
      simp_rw [← Config.countingMeasure_apply _ measurableSet_Ico,← Config.countingMeasure_apply _ measurableSet_Icc]
      exact measure_mono Ico_subset_Icc_self)
  · have hf := (hm 0 1).hasFiniteIntegral
    refine lt_of_eq_of_lt ?_ hf
    apply lintegral_congr
    intro ω
    simp only [pow_one,Config.realCount,← ofReal_norm_eq_enorm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((X ω).count_Icc_ne_top _ _)]

theorem ae_temperate_of_stationary (hX : Measurable X) (hst : Stationary P X) (hm : LocalMoment P X 1) :
    ∀ᵐ ω ∂P, (X ω).countingMeasure.HasTemperateGrowth := by
  obtain ⟨k,hk⟩ := (inferInstance : (volume : Measure ℝ).HasTemperateGrowth).exists_integrable
  let w (x : ℝ) := (1+‖x‖)^(-(k:ℝ))
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hK : Measurable (fun ω => (X ω).countingMeasure) := Config.measurable_countingMeasure.comp hX
  have hb : (∫⁻ ω, ∫⁻ x, ‖w x‖ₑ ∂(X ω).countingMeasure ∂P) < ∞ := by
    rw [← Measure.lintegral_bind hK.aemeasurable hw.enorm.aemeasurable,meanMeasure_eq_intensity hX hst hm]
    exact (hk.smul_measure (processIntensity_ne_top hm)).hasFiniteIntegral
  filter_upwards [ae_lt_top ((Measure.measurable_lintegral hw.enorm).comp hK) hb.ne] with ω hh
  exact ⟨k,hw.aestronglyMeasurable,hh⟩

theorem ae_summable_factorials_of_stationary (hX : Measurable X) (hst : Stationary P X) (hm : LocalMoment P X 1) :
    ∀ᵐ ω ∂P, ∀ n (F : SchwartzMap (Coordinates n) ℂ),
      Summable (fun l : Fin n ↪ (X ω).Label => F (fun i => (l i).1)) := by
  filter_upwards [ae_temperate_of_stationary hX hst hm] with ω hω
  letI := hω
  exact fun _ F => Config.summable_factorial _ F

/-- Positive-order Schwartz sums at every finite intensity, including intensity zero. -/
theorem integrable_factorial_of_stationary [IsFiniteMeasure P] (hX : Measurable X)
    (hst : Stationary P X) {n : ℕ} (hn : 0<n) (hm : LocalMoment P X n) (F : SchwartzMap (Coordinates n) ℂ) :
    Integrable (fun ω => (X ω).factorialSum F) P := by
  let d := processIntensity P X
  have h1 := LocalMoment.lower hX hn hm
  have hd : d ≠ ∞ := processIntensity_ne_top h1
  have he := meanMeasure_eq_intensity hX hst h1
  by_cases hz : d = 0
  · have hK : Measurable (fun ω => (X ω).countingMeasure) := Config.measurable_countingMeasure.comp hX
    change P.bind _ = d • volume at he
    rw [hz,zero_smul] at he
    have e := congrArg (fun μ : Measure ℝ => μ univ) he
    change P.bind (fun ω => (X ω).countingMeasure) univ = 0 at e
    rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable] at e
    have ha := (lintegral_eq_zero_iff' ((Measure.measurable_coe MeasurableSet.univ).comp hK).aemeasurable).mp e
    apply (integrable_zero Ω ℂ P).congr
    filter_upwards [ha] with ω h
    change 0 = ∑' l : Fin n ↪ (X ω).Label, F (fun i => (l i).1)
    have hem : IsEmpty ((X ω).Label) := ⟨fun l => by
      change (X ω).countingMeasure univ = 0 at h
      rw [Config.countingMeasure_apply _ MeasurableSet.univ,Config.count_eq_labelSum] at h
      have hle := ENNReal.le_tsum l (f := fun l : (X ω).Label => univ.indicator (fun _ => (1:ℝ≥0∞)) l.1)
      rw [h] at hle
      simpa using! hle⟩
    letI : IsEmpty (Fin n ↪ (X ω).Label) := ⟨fun l => hem.false (l ⟨0,hn⟩)⟩
    simp
  · let Q := d⁻¹ • P
    have hnz : d⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hd
    have hfin : d⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hz
    have hu : UnitIntensity Q X := by
      apply (unitIntensity_iff_mean_volume hX).mpr
      have hK : Measurable (fun ω => (X ω).countingMeasure) := Config.measurable_countingMeasure.comp hX
      have hlin : Q.bind (fun ω => (X ω).countingMeasure) = d⁻¹ • P.bind (fun ω => (X ω).countingMeasure) := by
        ext s hs
        rw [Measure.bind_apply hs hK.aemeasurable,Measure.smul_apply,Measure.bind_apply hs hK.aemeasurable,smul_eq_mul]
        exact lintegral_smul_measure _ _
      rw [hlin,he,smul_smul,show d⁻¹ * processIntensity P X = 1 from ENNReal.inv_mul_cancel hz hd,one_smul]
    have hsQ : Stationary Q X := by
      intro t
      unfold Q
      have hmT : Measurable (fun ω => (X ω).translate t) := (Config.measurable_translate t).comp hX
      rw [Measure.map_smul _ hmT.aemeasurable,
        Measure.map_smul _ hX.aemeasurable, hst t]
    have hmQ : LocalMoment Q X n := fun a b => (hm a b).smul_measure hfin
    exact (integrable_smul_measure hnz hfin).mp (integrable_factorial_general hX hsQ hu hn hmQ F)

#print axioms meanMeasure_eq_intensity
#print axioms ae_summable_factorials_of_stationary
#print axioms integrable_factorial_of_stationary
end Work2.Model
