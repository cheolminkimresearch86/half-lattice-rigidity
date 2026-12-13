module

public import Work2.W8AnchorTest

@[expose] public section

noncomputable section
open MeasureTheory Set Classical
open scoped ENNReal
namespace Work2.Model
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Per-unit-length mass of identical occurrence labels. -/
def processIntensity (P : Measure Ω) (X : Ω → Config) : ℝ≥0∞ :=
  ∫⁻ ω, (X ω).count (Ico 0 1) ∂P

variable {P : Measure Ω} {X : Ω → Config}

theorem processIntensity_eq_one (hX : Measurable X) (hu : UnitIntensity P X) :
    processIntensity P X = 1 := by
  have hK : Measurable (fun ω => (X ω).countingMeasure) := Config.measurable_countingMeasure.comp hX
  have h := congrArg (fun μ : Measure ℝ => μ (Ico 0 1)) (meanMeasure_eq_volume hX hu)
  change P.bind (fun ω => (X ω).countingMeasure) (Ico 0 1) = volume (Ico 0 1) at h
  rw [Measure.bind_apply measurableSet_Ico hK.aemeasurable, Real.volume_Ico] at h
  simpa [processIntensity, Config.countingMeasure_apply _ measurableSet_Ico] using h

private def splitPair (L : Type*) : (Fin 2 ↪ L) ⊕ L ≃ L × L := by
  let e : (Fin 2 ↪ L) ⊕ L → L × L := Sum.elim (fun p => (p 0,p 1)) (fun p => (p,p))
  apply Equiv.ofBijective e
  constructor
  · intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        apply congrArg Sum.inl
        apply Function.Embedding.ext
        intro i
        fin_cases i
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h
      | inr y =>
        exfalso
        exact (by decide : (0:Fin 2) ≠ 1) (x.injective ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm))
    | inr x =>
      cases y with
      | inl y =>
        exfalso
        exact (by decide : (0:Fin 2) ≠ 1) (y.injective ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)))
      | inr y => exact congrArg Sum.inr (congrArg Prod.fst h)
  · rintro ⟨x,y⟩
    by_cases he : x = y
    · subst y
      exact ⟨Sum.inr x,rfl⟩
    · let p : Fin 2 ↪ L := ⟨![x,y],by
            intro i j h
            fin_cases i <;> fin_cases j <;> simp_all⟩
      exact ⟨Sum.inl p,rfl⟩

/-- An absolutely summable ordinary labelled pair sum splits into its
factorial component and the identical-label diagonal. -/
theorem tsum_split_label_pairs {L : Type*} (f : L × L → ℝ) (hf : Summable f) :
    (∑' z,f z) = (∑' l : Fin 2 ↪ L, f (l 0,l 1)) + ∑' l : L,f (l,l) := by
  have h := (splitPair L).summable_iff.mpr hf
  rw [←(splitPair L).tsum_eq f]
  exact (h.comp_injective Sum.inl_injective).tsum_sum (h.comp_injective Sum.inr_injective)

theorem Config.rawPairs_split_diagonal (C : Config) (s : Set ℝ) :
    C.rawPairs s =
      (∑' l : Fin 2 ↪ C.Label, if (l 0).1 ∈ Ico 0 1 ∧ (l 1).1-(l 0).1 ∈ s then (1:ℝ≥0∞) else 0) +
      (if 0 ∈ s then C.count (Ico 0 1) else 0) := by
  classical
  let g (l : C.Label × C.Label) : ℝ≥0∞ :=
    if l.1.1 ∈ Ico 0 1 ∧ l.2.1-l.1.1 ∈ s then 1 else 0
  change (∑' p, g p) = _
  rw [← (splitPair C.Label).tsum_eq g, ENNReal.summable.tsum_sum ENNReal.summable]
  congr 1
  change (∑' l : C.Label, if l.1 ∈ Ico 0 1 ∧ l.1-l.1 ∈ s then (1:ℝ≥0∞) else 0) = _
  rw [C.count_eq_labelSum]
  by_cases h : 0 ∈ s <;> simp [h, Set.indicator]

theorem factorialPairReduced_apply (hX : Measurable X) {s : Set ℝ} (hs : MeasurableSet s) :
    factorialPairReduced P X s =
      ∫⁻ ω, ∑' l : Fin 2 ↪ (X ω).Label,
        if (l 0).1 ∈ Ico 0 1 ∧ (l 1).1-(l 0).1 ∈ s then (1:ℝ≥0∞) else 0 ∂P := by
  classical
  rw [factorialPairReduced, Measure.map_apply (measurable_pi_apply 0) hs, factorialReduced, unitSlice_apply _ ((measurable_pi_apply 0) hs),
    factorialAnchorLaw, tupleAnchorLaw_apply hX _ _ (measurableSet_Ico.prod ((measurable_pi_apply 0) hs))]
  apply lintegral_congr
  intro ω
  rw [Config.sampleAnchor_apply _ _ _ (measurableSet_Ico.prod ((measurable_pi_apply 0) hs))]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply tsum_congr
  intro l
  unfold Set.indicator
  split_ifs <;> first | rfl | contradiction

theorem reducedPairMeasure_diagonal (hX : Measurable X) :
    reducedPairMeasure P X = factorialPairReduced P X + processIntensity P X • Measure.dirac 0 := by
  classical
  ext s hs
  have hK : Measurable (fun ω => (X ω).rawPairMeasure) := Config.measurable_rawPairMeasure.comp hX
  have hc : Measurable (fun ω => (X ω).count (Ico 0 1)) :=
    (Config.measurable_count measurableSet_Ico).comp hX
  rw [reducedPairMeasure, Measure.bind_apply hs hK.aemeasurable, Measure.add_apply,
    factorialPairReduced_apply hX hs, Measure.smul_apply, Measure.dirac_apply' _ hs]
  simp_rw [Config.rawPairMeasure_apply _ hs, Config.rawPairs_split_diagonal]
  by_cases h : 0 ∈ s
  · simp only [h, ↓reduceIte, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    exact lintegral_add_right _ hc
  · simp [h, Set.indicator]

#print axioms reducedPairMeasure_diagonal
#print axioms processIntensity_eq_one
end Work2.Model
