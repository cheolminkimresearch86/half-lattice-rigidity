module

public import Work2.W8AnchorTest

@[expose] public section

noncomputable section
open MeasureTheory Set Classical
open scoped ENNReal
namespace Work2.Model

def relativePoint {n : ℕ} (u : Coordinates n) : Coordinates (n+1) :=
  Fin.cons (0:ℝ) u

theorem measurable_relativePoint {n : ℕ} (i : Fin (n+1)) :
    Measurable (fun u : Coordinates n => relativePoint u i) :=
  Fin.cases measurable_const (fun j => measurable_pi_apply j) i

def reanchorGaps {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (u : Coordinates n) : Coordinates n :=
  fun j => relativePoint u (σ j.succ) - relativePoint u (σ 0)

def reanchorTuple {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (p : ℝ × Coordinates n) :
    ℝ × Coordinates n := (p.1 + relativePoint p.2 (σ 0), reanchorGaps σ p.2)

theorem measurable_reanchorGaps {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : Measurable (reanchorGaps σ) :=
  Measurable.of_eval fun j => (measurable_relativePoint _).sub (measurable_relativePoint _)

theorem measurable_reanchorTuple {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : Measurable (reanchorTuple σ) :=
  (measurable_fst.add ((measurable_relativePoint _).comp measurable_snd)).prodMk
    ((measurable_reanchorGaps σ).comp measurable_snd)

theorem reanchor_chart {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (x : Coordinates (n+1)) :
    reanchorTuple σ (anchorChart x) = anchorChart (x ∘ σ) := by
  have h (k : Fin (n+1)) : relativePoint (anchorChart x).2 k = x k - x 0 :=
    Fin.cases (by simp [relativePoint]) (fun j => rfl) k
  apply Prod.ext
  · change x 0 + relativePoint _ (σ 0) = x (σ 0)
    rw [h]; ring
  · funext j
    change relativePoint (anchorChart x).2 (σ j.succ) - relativePoint (anchorChart x).2 (σ 0) = x (σ j.succ) - x (σ 0)
    rw [h, h]
    ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem tupleAnchorLaw_permute (hX : Measurable X) {n : ℕ} (b : Bool)
    (σ : Equiv.Perm (Fin (n+1))) {s : Set (ℝ × Coordinates n)} (hs : MeasurableSet s) :
    tupleAnchorLaw P X n b (reanchorTuple σ ⁻¹' s) = tupleAnchorLaw P X n b s := by
  rw [tupleAnchorLaw_apply hX _ _ ((measurable_reanchorTuple _) hs), tupleAnchorLaw_apply hX _ _ hs]
  apply lintegral_congr
  intro ω
  let C := X ω
  rw [Config.sampleAnchor_apply _ _ _ ((measurable_reanchorTuple _) hs), Config.sampleAnchor_apply _ _ _ hs]
  have h (l : Fin (n+1) → C.Label) :
      (reanchorTuple σ ⁻¹' s).indicator (1 : (ℝ × Coordinates n) → ℝ≥0∞) (anchorChart (fun i => (l i).1)) =
        s.indicator 1 (anchorChart (fun i => (l (σ i)).1)) := by
    change s.indicator 1 (reanchorTuple σ (anchorChart (fun i => (l i).1))) = _
    rw [reanchor_chart]
    rfl
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (tsum_congr (fun l : Fin (n+1) ↪ C.Label => h l)).trans
      ((σ.symm.embeddingCongr (Equiv.refl C.Label)).tsum_eq (fun l : Fin (n+1) ↪ C.Label => s.indicator 1 (anchorChart (fun i => (l i).1))))
  · simp only [↓reduceIte]
    exact (tsum_congr h).trans ((σ.symm.arrowCongr (Equiv.refl C.Label)).tsum_eq (fun l : Fin (n+1) → C.Label => s.indicator 1 (anchorChart (fun i => (l i).1))))

theorem reduced_reanchor (hX : Measurable X) (hst : Stationary P X) {n : ℕ} (b : Bool)
    (hm : LocalMoment P X (n+1)) (σ : Equiv.Perm (Fin (n+1))) :
    (unitSlice (tupleAnchorLaw P X n b)).map (reanchorGaps σ) = unitSlice (tupleAnchorLaw P X n b) := by
  let μ := tupleAnchorLaw P X n b
  let ν := unitSlice μ
  letI : IsFiniteMeasureOnCompacts μ := tupleAnchorLaw_finiteOnCompacts hX n b hm
  letI : IsFiniteMeasureOnCompacts ν := finiteOnCompacts_unitSlice _
  have fac : μ = volume.prod ν := tupleAnchorLaw_eq_prod hX hst n b hm
  ext s hs
  let A : Set (ℝ × Coordinates n) := Ico 0 1 ×ˢ s
  have hA : MeasurableSet A := measurableSet_Ico.prod hs
  have eq : μ (reanchorTuple σ ⁻¹' A) = μ A := tupleAnchorLaw_permute hX b σ hA
  change ν.map _ s = unitSlice μ s
  rw [Measure.map_apply (measurable_reanchorGaps _) hs, unitSlice_apply μ hs]
  change ν (reanchorGaps σ ⁻¹' s) = μ A
  rw [← eq, fac, Measure.prod_apply_symm ((measurable_reanchorTuple _) hA)]
  rw [← lintegral_indicator_one ((measurable_reanchorGaps _) hs)]
  apply lintegral_congr
  intro u
  by_cases h : reanchorGaps σ u ∈ s
  · have ee : (fun t => (t,u)) ⁻¹' (reanchorTuple σ ⁻¹' A) =
        Ico (-(relativePoint u (σ 0))) (1-relativePoint u (σ 0)) := by
      ext t
      change ((t+_ ∈ Ico 0 1) ∧ reanchorGaps σ u ∈ s) ↔ _
      simp only [Set.mem_Ico,h,and_true]
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    rw [ee, Real.volume_Ico,Set.indicator_of_mem (show u ∈ reanchorGaps σ ⁻¹' s from h)]
    simp
  · have ee : (fun t => (t,u)) ⁻¹' (reanchorTuple σ ⁻¹' A) = ∅ := by
      ext t
      change ((t+_ ∈ Ico 0 1) ∧ reanchorGaps σ u ∈ s) ↔ False
      simp [h]
    rw [ee, measure_empty,Set.indicator_of_notMem (show u ∉ reanchorGaps σ ⁻¹' s from h)]

theorem scalarGap_reflection (hX : Measurable X) (hst : Stationary P X) (b : Bool)
    (hm : LocalMoment P X 2) :
    ((unitSlice (tupleAnchorLaw P X 1 b)).map (fun u => u 0)).map (fun t : ℝ => -t) =
      (unitSlice (tupleAnchorLaw P X 1 b)).map (fun u => u 0) := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have he (u : Coordinates 1) : reanchorGaps σ u 0 = -(u 0) := by
    simp [reanchorGaps,σ,relativePoint]
  have H := congrArg (Measure.map (fun u : Coordinates 1 => u 0)) (reduced_reanchor hX hst b hm σ)
  rw [Measure.map_map (measurable_pi_apply 0) (measurable_reanchorGaps _)] at H
  rw [Measure.map_map (show Measurable (fun t : ℝ => -t) from measurable_neg) (measurable_pi_apply 0)]
  convert! H using 2
  funext u
  exact (he u).symm

theorem reducedPairMeasure_reflection (hX : Measurable X) (hst : Stationary P X) (hm : LocalMoment P X 2) :
    (reducedPairMeasure P X).map (fun t : ℝ => -t) = reducedPairMeasure P X := by
  rw [← ordinaryReduced_eq_rawPair hX]
  exact scalarGap_reflection hX hst true hm

theorem factorialPairReduced_reflection (hX : Measurable X) (hst : Stationary P X) (hm : LocalMoment P X 2) :
    (factorialPairReduced P X).map (fun t : ℝ => -t) = factorialPairReduced P X :=
  scalarGap_reflection hX hst false hm

theorem factorialReduced_triple_swap (hX : Measurable X) (hst : Stationary P X) (hm : LocalMoment P X 3) :
    (factorialReduced P X 2).map (fun u => ![u 1,u 0]) = factorialReduced P X 2 := by
  have H := reduced_reanchor hX hst false hm (Equiv.swap (1:Fin 3) 2)
  convert! H using 2
  funext u i
  have h0 : Equiv.swap (1:Fin 3) 2 0 = 0 := by decide
  have h1 : Equiv.swap (1:Fin 3) 2 1 = 2 := by decide
  have h2 : Equiv.swap (1:Fin 3) 2 2 = 1 := by decide
  fin_cases i
  · change u 1 = relativePoint u (Equiv.swap (1:Fin 3) 2 1) - relativePoint u (Equiv.swap (1:Fin 3) 2 0)
    rw [h1,h0]
    exact (sub_zero _).symm
  · change u 0 = relativePoint u (Equiv.swap (1:Fin 3) 2 2) - relativePoint u (Equiv.swap (1:Fin 3) 2 0)
    rw [h2,h0]
    exact (sub_zero _).symm

theorem factorialReduced_triple_newAnchor (hX : Measurable X) (hst : Stationary P X) (hm : LocalMoment P X 3) :
    (factorialReduced P X 2).map (fun u => ![-u 0,u 1-u 0]) = factorialReduced P X 2 := by
  have H := reduced_reanchor hX hst false hm (Equiv.swap (0:Fin 3) 1)
  convert! H using 2
  funext u i
  have h0 : Equiv.swap (0:Fin 3) 1 0 = 1 := by decide
  have h1 : Equiv.swap (0:Fin 3) 1 1 = 0 := by decide
  have h2 : Equiv.swap (0:Fin 3) 1 2 = 2 := by decide
  fin_cases i
  · change -u 0 = relativePoint u (Equiv.swap (0:Fin 3) 1 1) - relativePoint u (Equiv.swap (0:Fin 3) 1 0)
    rw [h1,h0]
    exact (zero_sub _).symm
  · change u 1-u 0 = relativePoint u (Equiv.swap (0:Fin 3) 1 2) - relativePoint u (Equiv.swap (0:Fin 3) 1 0)
    rw [h2,h0]
    rfl

#print axioms reducedPairMeasure_reflection
#print axioms factorialReduced_triple_newAnchor
#print axioms reduced_reanchor
end Work2.Model
