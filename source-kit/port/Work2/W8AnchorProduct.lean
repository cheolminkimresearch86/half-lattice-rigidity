module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-! A stationary anchor separates as Lebesgue measure times its unit-strip law. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology
namespace Work2.Model

variable {D : Type*} [NormedAddCommGroup D] [SecondCountableTopology D]
    [ProperSpace D] [MeasurableSpace D] [BorelSpace D]

def unitSlice (μ : Measure (ℝ × D)) : Measure D :=
  (μ.restrict (Ico (0:ℝ) 1 ×ˢ univ)).map Prod.snd

theorem unitSlice_apply (μ : Measure (ℝ × D)) {s : Set D} (hs : MeasurableSet s) :
    unitSlice μ s = μ (Ico 0 1 ×ˢ s) := by
  rw [unitSlice, Measure.map_apply measurable_snd hs,
    Measure.restrict_apply (measurable_snd hs)]
  congr 1
  ext p
  simp [Set.mem_prod, and_left_comm, and_comm]

private def anchorOn (μ : Measure (ℝ × D)) (s : Set D) : Measure ℝ :=
  (μ.restrict (univ ×ˢ s)).map Prod.fst

private theorem anchorOn_apply (μ : Measure (ℝ × D)) (s : Set D) {a : Set ℝ}
    (ha : MeasurableSet a) : anchorOn μ s a = μ (a ×ˢ s) := by
  rw [anchorOn, Measure.map_apply measurable_fst ha, Measure.restrict_apply (measurable_fst ha)]
  congr 1
  ext p
  simp [Set.mem_prod]

theorem finiteOnCompacts_unitSlice (μ : Measure (ℝ × D)) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (unitSlice μ) := by
  constructor
  intro s hs
  rw [unitSlice_apply μ hs.measurableSet]
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Ico_subset_Icc_self Subset.rfl))
    ((isCompact_Icc.prod hs).measure_lt_top)

theorem anchor_eq_prod (μ : Measure (ℝ × D)) [IsFiniteMeasureOnCompacts μ]
    (hstat : ∀ (t : ℝ) (s : Set (ℝ × D)), MeasurableSet s →
      μ ((fun p : ℝ × D => (t + p.1,p.2)) ⁻¹' s) = μ s) :
    μ = volume.prod (unitSlice μ) := by
  letI := finiteOnCompacts_unitSlice μ
  apply Eq.symm
  apply Measure.prod_eq
  intro a s ha hs
  have hb (B : Set D) (hB : MeasurableSet B) (K : Set D) (hK : IsCompact K) (hBK : B ⊆ K) :
      μ (a ×ˢ B) = volume a * unitSlice μ B := by
    let ν := anchorOn μ B
    letI : IsFiniteMeasureOnCompacts ν := by
      constructor
      intro k hk
      rw [show ν k = μ (k ×ˢ B) from anchorOn_apply μ B hk.measurableSet]
      exact lt_of_le_of_lt (measure_mono (Set.prod_mono Subset.rfl hBK)) ((hk.prod hK).measure_lt_top)
    letI : ν.IsAddLeftInvariant := by
      constructor
      intro t
      ext k hk
      rw [Measure.map_apply (measurable_const_add t) hk]
      simp only [ν, anchorOn_apply μ B hk, anchorOn_apply μ B ((measurable_const_add t) hk)]
      exact hstat t (k ×ˢ B) (hk.prod hB)
    have e := Measure.isAddLeftInvariant_eq_smul ν (volume : Measure ℝ)
    have eval (k : Set ℝ) (hk : MeasurableSet k) :=
      congrArg (fun m : Measure ℝ => m k) e
    have u := eval (Ico 0 1) measurableSet_Ico
    have v := eval a ha
    simp only [ν, anchorOn_apply μ B measurableSet_Ico, Measure.smul_apply,
      Real.volume_Ico, sub_zero, ENNReal.ofReal_one, ENNReal.smul_def, smul_eq_mul, mul_one] at u
    simp only [ν, anchorOn_apply μ B ha, Measure.smul_apply,
      ENNReal.smul_def, smul_eq_mul] at v
    rw [unitSlice_apply μ hB, u, mul_comm]
    exact v
  let b (j : ℕ) := s ∩ closedBall 0 j
  have bm : Monotone b := fun i j hij => inter_subset_inter_right _ (closedBall_subset_closedBall (by exact_mod_cast hij))
  have bu : ⋃ j, b j = s := by
    ext x
    simp only [mem_iUnion, b, mem_inter_iff]
    constructor
    · rintro ⟨_,h,_⟩; exact h
    · intro hx
      obtain ⟨j,hj⟩ := exists_nat_ge (dist x 0)
      exact ⟨j,hx,hj⟩
  have pm : Monotone (fun j => a ×ˢ b j) := fun i j hij => Set.prod_mono Subset.rfl (bm hij)
  have pu : ⋃ j, a ×ˢ b j = a ×ˢ s := by rw [← Set.prod_iUnion, bu]
  rw [← pu, pm.measure_iUnion, ← bu, bm.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_congr fun j => hb _ (hs.inter measurableSet_closedBall) _ (isCompact_closedBall _ _) inter_subset_right

end Work2.Model
