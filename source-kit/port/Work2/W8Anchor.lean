module

public import Work2.W8AnchorProduct
public import Work2.GeneralOccurrence
public import Work2.Formulation

@[expose] public section

/-! Stationary disintegration for factorial tuples of every positive order.
The mean includes the translated first point as one coordinate of the law. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace Work2.Model

def anchorChart {n : ℕ} (x : Coordinates (n+1)) : ℝ × Coordinates n :=
  (x 0, fun j => x j.succ - x 0)

theorem measurable_anchorChart (n : ℕ) : Measurable (@anchorChart n) :=
  (measurable_pi_apply 0).prodMk (Measurable.of_eval fun j =>
    (measurable_pi_apply j.succ).sub (measurable_pi_apply 0))

namespace Config

def translateLabel (C : Config) (t : ℝ) : C.Label ≃ (C.translate t).Label :=
  Equiv.sigmaCongr (Equiv.addRight t) fun x =>
    finCongr (by change C.mult x = C.mult (x+t-t); rw [add_sub_cancel_right])

@[simp] theorem translateLabel_pos (C : Config) (t : ℝ) (l : C.Label) :
    (C.translateLabel t l).1 = l.1 + t := rfl

/-- Ordinary tuples allow a label to recur. Factorial tuples consist of embeddings. -/
def sampleAnchor (C : Config) (n : ℕ) (ordinary : Bool) : Measure (ℝ × Coordinates n) :=
  if ordinary then Measure.sum (fun l : Fin (n+1) → C.Label =>
    Measure.dirac (anchorChart (fun i => (l i).1)))
  else Measure.sum (fun l : Fin (n+1) ↪ C.Label =>
    Measure.dirac (anchorChart (fun i => (l i).1)))

theorem sampleAnchor_apply (C : Config) (n : ℕ) (b : Bool) {s : Set (ℝ × Coordinates n)}
    (hs : MeasurableSet s) :
    C.sampleAnchor n b s = if b then ∑' l : Fin (n+1) → C.Label,
      s.indicator 1 (anchorChart (fun i => (l i).1)) else
      ∑' l : Fin (n+1) ↪ C.Label, s.indicator 1 (anchorChart (fun i => (l i).1)) := by
  cases b <;> simp only [sampleAnchor, Bool.false_eq_true, ↓reduceIte, Measure.sum_apply _ hs,
    Measure.dirac_apply' _ hs, Pi.one_def]

theorem measurable_sampleAnchor (n : ℕ) (b : Bool) : Measurable (fun C : Config => C.sampleAnchor n b) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [sampleAnchor_apply _ _ _ hs]
  let f : Coordinates (n+1) → ℝ≥0∞ := s.indicator 1 ∘ anchorChart
  have hf : Measurable f := (measurable_const.indicator hs).comp (measurable_anchorChart n)
  cases b
  · exact measurable_injective_sum id measurable_id hf
  · exact measurable_tuple_sum (n+1) id measurable_id
      ((hf.comp (Measurable.of_eval fun i => (measurable_pi_apply i).fst)).comp measurable_snd)

theorem sampleAnchor_translate (C : Config) (n : ℕ) (b : Bool) (t : ℝ)
    {s : Set (ℝ × Coordinates n)} (hs : MeasurableSet s) :
    (C.translate t).sampleAnchor n b s =
      C.sampleAnchor n b ((fun p : ℝ × Coordinates n => (t+p.1,p.2)) ⁻¹' s) := by
  have hm : Measurable (fun p : ℝ × Coordinates n => (t+p.1,p.2)) :=
    (measurable_const.add measurable_fst).prodMk measurable_snd
  rw [sampleAnchor_apply _ _ _ hs, sampleAnchor_apply _ _ _ (hm hs)]
  have h (l : Fin (n+1) → C.Label) : anchorChart (fun i => (C.translateLabel t (l i)).1) =
      (t+(l 0).1,fun j : Fin n => (l j.succ).1-(l 0).1) := by
    ext <;> simp [anchorChart, add_comm]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let e := Equiv.embeddingCongr (Equiv.refl (Fin (n+1))) (C.translateLabel t)
    rw [← e.tsum_eq]
    apply tsum_congr
    intro l
    change s.indicator 1 (anchorChart (fun i => (C.translateLabel t (l i)).1)) = _
    rw [h]
    rfl
  · simp only [↓reduceIte]
    let e := Equiv.arrowCongr (Equiv.refl (Fin (n+1))) (C.translateLabel t)
    rw [← e.tsum_eq]
    apply tsum_congr
    intro l
    change s.indicator 1 (anchorChart (fun i => (C.translateLabel t (l i)).1)) = _
    rw [h]
    rfl

end Config

variable {Ω : Type*} [MeasurableSpace Ω]
def tupleAnchorLaw (P : Measure Ω) (X : Ω → Config) (n : ℕ) (b : Bool) :
    Measure (ℝ × Coordinates n) := P.bind (fun ω => (X ω).sampleAnchor n b)

abbrev factorialAnchorLaw (P : Measure Ω) (X : Ω → Config) (n : ℕ) := tupleAnchorLaw P X n false
def factorialReduced (P : Measure Ω) (X : Ω → Config) (n : ℕ) := unitSlice (factorialAnchorLaw P X n)

variable {P : Measure Ω} {X : Ω → Config}

theorem tupleAnchorLaw_apply (hX : Measurable X) (n : ℕ) (b : Bool) {s : Set (ℝ × Coordinates n)}
    (hs : MeasurableSet s) : tupleAnchorLaw P X n b s = ∫⁻ ω, (X ω).sampleAnchor n b s ∂P :=
  Measure.bind_apply hs ((Config.measurable_sampleAnchor n b).comp hX).aemeasurable

theorem tupleAnchorLaw_invariant (hX : Measurable X) (hst : Stationary P X) (n : ℕ) (b : Bool)
    (t : ℝ) (s : Set (ℝ × Coordinates n)) (hs : MeasurableSet s) :
    tupleAnchorLaw P X n b ((fun p : ℝ × Coordinates n => (t+p.1,p.2)) ⁻¹' s) =
      tupleAnchorLaw P X n b s := by
  have hm : Measurable (fun p : ℝ × Coordinates n => (t+p.1,p.2)) :=
    (measurable_const.add measurable_fst).prodMk measurable_snd
  rw [tupleAnchorLaw_apply hX _ _ (hm hs), tupleAnchorLaw_apply hX _ _ hs]
  simp_rw [← Config.sampleAnchor_translate _ _ _ _ hs]
  have he := congrArg (fun μ => ∫⁻ C : Config, C.sampleAnchor n b s ∂μ) (hst t)
  change (∫⁻ C : Config, C.sampleAnchor n b s ∂P.map _) = ∫⁻ C, C.sampleAnchor n b s ∂P.map X at he
  have hf : Measurable (fun C : Config => C.sampleAnchor n b s) := (Measure.measurable_coe hs).comp (Config.measurable_sampleAnchor n b)
  have ht : Measurable (fun ω => (X ω).translate t) := (Config.measurable_translate t).comp hX
  rwa [lintegral_map hf ht, lintegral_map hf hX] at he

private theorem tensor_indicator (w : α → ℝ≥0∞) (n : ℕ) :
    (∑' s : Fin n → α, ∏ i, w (s i)) = (∑' i, w i)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right, pow_succ']

theorem Config.sampleAnchor_le_count_pow (C : Config) (n : ℕ) (b : Bool)
    {s : Set (ℝ × Coordinates n)} (hs : MeasurableSet s) (a z : ℝ)
    (hbox : ∀ x : Coordinates (n+1), anchorChart x ∈ s → ∀ i, x i ∈ Icc a z) :
    C.sampleAnchor n b s ≤ (C.count (Icc a z))^(n+1) := by
  classical
  let w (l : C.Label) : ℝ≥0∞ := (Icc a z).indicator 1 l.1
  have hw (l : Fin (n+1) → C.Label) :
      s.indicator (fun _ => (1 : ℝ≥0∞)) (anchorChart (fun i => (l i).1)) ≤ ∏ i, w (l i) := by
    by_cases hh : anchorChart (fun i => (l i).1) ∈ s
    · simp [Set.indicator_of_mem hh, w, Set.indicator_of_mem (hbox _ hh _)]
    · simp [Set.indicator_of_notMem hh]
  rw [C.count_eq_labelSum, ← tensor_indicator]
  rw [C.sampleAnchor_apply _ _ hs]
  cases b
  · exact (ENNReal.tsum_le_tsum (fun l : Fin (n+1) ↪ C.Label => hw l)).trans
      (ENNReal.tsum_comp_le_tsum_of_injective DFunLike.coe_injective (fun l : Fin (n+1) → C.Label => ∏ i, w (l i)))
  · exact ENNReal.tsum_le_tsum hw

theorem tupleAnchorLaw_finiteOnCompacts (hX : Measurable X) (n : ℕ) (b : Bool)
    (hm : LocalMoment P X (n+1)) : IsFiniteMeasureOnCompacts (tupleAnchorLaw P X n b) := by
  constructor
  intro s hs
  obtain ⟨R,hR⟩ := hs.isBounded.subset_closedBall (0 : ℝ × Coordinates n)
  have hb : ∀ x : Coordinates (n+1), anchorChart x ∈ s → ∀ i, x i ∈ Icc (-(2*|R|)) (2*|R|) := by
    intro x hx
    have h := hR hx
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at h
    have h0 : |x 0| ≤ |R| := h.1.trans (le_abs_self _)
    apply Fin.cases
    · exact abs_le.mp (h0.trans (by linarith [abs_nonneg R]))
    · intro j
      have hj := (norm_le_pi_norm (fun j : Fin n => x j.succ - x 0) j).trans (h.2.trans (le_abs_self _))
      rw [Real.norm_eq_abs] at hj
      exact abs_le.mp (by calc
        |x j.succ| = |(x j.succ - x 0) + x 0| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by linarith)
  rw [tupleAnchorLaw_apply hX _ _ hs.measurableSet]
  refine lt_of_le_of_lt (lintegral_mono fun ω => (X ω).sampleAnchor_le_count_pow n b hs.measurableSet _ _ hb) ?_
  have hf := (hm (-(2*|R|)) (2*|R|)).hasFiniteIntegral
  apply lt_of_eq_of_lt ?_ hf
  apply lintegral_congr
  intro ω
  simp only [Config.realCount, ← ofReal_norm_eq_enorm, Real.norm_of_nonneg (pow_nonneg ENNReal.toReal_nonneg _),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ((X ω).count_Icc_ne_top _ _)]

theorem tupleAnchorLaw_eq_prod (hX : Measurable X) (hs : Stationary P X) (n : ℕ) (b : Bool)
    (hm : LocalMoment P X (n+1)) : tupleAnchorLaw P X n b = volume.prod (unitSlice (tupleAnchorLaw P X n b)) := by
  letI := tupleAnchorLaw_finiteOnCompacts hX n b hm
  exact anchor_eq_prod _ (tupleAnchorLaw_invariant hX hs n b)

theorem factorialAnchorLaw_eq_prod (hX : Measurable X) (hs : Stationary P X) (n : ℕ)
    (hm : LocalMoment P X (n+1)) : factorialAnchorLaw P X n = volume.prod (factorialReduced P X n) :=
  tupleAnchorLaw_eq_prod hX hs n false hm

end Work2.Model
