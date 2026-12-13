module

public import W14Arithmetic

@[expose] public section

/-! The precise short-spacing part of ESH in §6.3, with the strict positive
lower endpoint, as a consequence of the stronger fixed-cutoff pair bound. -/
noncomputable section
open Filter Finset Set MeasureTheory Classical
open scoped Topology
namespace Work2.Arithmetic
open W10 CountBridge

/-- Both heights belong to (0,T]. The two mixed classes have equal size.
The high, mixed and low classes use exactly the same occurrence labels as
`fullPairs`, with the additional strict lower bound on the normalized gap. -/
def positiveGapPairs (h : normalizedCounting) (T ell : ℝ) : ℕ :=
  let γ := fun i => (occurrenceOrder h i).height
  let w := (ordinates h).heightWindow γ 0 T
  let gap := fun a b : ℝ => |a-b| * Real.log T/(2*Real.pi)
  (∑ i ∈ w, (w.filter (fun j => i≠j ∧ 0 < gap (γ j) (γ i) ∧ gap (γ j) (γ i) ≤ ell)).card) +
  2 * (((lowPrefix T) ×ˢ w).filter (fun ij =>
    0 < gap (γ ij.2) ij.1.1.val ∧ gap (γ ij.2) ij.1.1.val ≤ ell)).card +
  (((lowPrefix T) ×ˢ (lowPrefix T)).filter (fun ij =>
    ij.1≠ij.2 ∧ 0 < gap ij.1.1.val ij.2.1.val ∧ gap ij.1.1.val ij.2.1.val ≤ ell)).card

theorem positiveGapPairs_le (h : normalizedCounting) (T : ℝ) {ell b : ℝ} (hle : ell ≤ b) :
    positiveGapPairs h T ell ≤ fullPairs h T b := by
  unfold positiveGapPairs fullPairs Ordinates.heightShort crossCount lowPairs
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add ?_ (Nat.mul_le_mul_left 2 ?_)) ?_
  · apply Finset.sum_le_sum
    intro i _
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hw,hne,_,hgap⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hw,hne,le_trans hgap hle⟩
  · apply Finset.card_le_card
    intro ij hij
    obtain ⟨hw,_,hgap⟩ := Finset.mem_filter.mp hij
    exact Finset.mem_filter.mpr ⟨hw,le_trans hgap hle⟩
  · apply Finset.card_le_card
    intro ij hij
    obtain ⟨hw,hne,_,hgap⟩ := Finset.mem_filter.mp hij
    exact Finset.mem_filter.mpr ⟨hw,hne,le_trans hgap hle⟩

theorem positive_gap_density (rh : RiemannHypothesis)
    (hg : GapCondition (ordinates (actual_normalizedCounting rh)))
    {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hb' : b < 1/2) (hf : ∀ᶠ T in atTop, f T ≤ b) :
    let h := actual_normalizedCounting rh
    Tendsto (fun T => (positiveGapPairs h T (f T) : ℝ) / fullCount h T) atTop (𝓝 0) := by
  let h := actual_normalizedCounting rh
  apply squeeze_zero' _ _ ((theorem_three rh hg).2.2.2 b hb hb')
  · filter_upwards with T
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [hf] with T hT
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (positiveGapPairs_le h T hT)) (Nat.cast_nonneg _)

theorem vanishing_spacing_cutoff (rh : RiemannHypothesis)
    (hg : GapCondition (ordinates (actual_normalizedCounting rh)))
    {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    let h := actual_normalizedCounting rh
    Tendsto (fun T => (positiveGapPairs h T (f T) : ℝ) / fullCount h T) atTop (𝓝 0) :=
  positive_gap_density rh hg (b:=1/4) (by norm_num) (by norm_num)
    (hf.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)))

theorem theorem_three_esh (rh : RiemannHypothesis)
    (hg : GapCondition (ordinates (actual_normalizedCounting rh))) :
    let h := actual_normalizedCounting rh
    Tendsto (fun T => (fullSimple h T : ℝ) / fullCount h T) atTop (𝓝 1) ∧
    Tendsto (fun ell : ℝ => Filter.limsup
      (fun T => (positiveGapPairs h T ell : ℝ) / fullCount h T) atTop) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨(theorem_three rh hg).2.2.1, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with ell hell hel
  exact (positive_gap_density rh hg (f:=fun _ => ell) (b:=ell) hell hel
    (Eventually.of_forall fun _ => le_rfl)).limsup_eq.symm

#check vanishing_spacing_cutoff
#check theorem_three_esh
#print axioms positiveGapPairs_le
#print axioms positive_gap_density
#print axioms vanishing_spacing_cutoff
#print axioms theorem_three_esh
end Work2.Arithmetic
