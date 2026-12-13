module

public import Work2.W10Arithmetic

@[expose] public section

/-! From absence of large-height unfolded pair defects in every bounded
window to the manuscript density-one adjacent-gap condition. -/
noncomputable section
open Finset Set Filter
open scoped Topology
namespace Work2.W10.Ordinates

def longGaps (Y : Ordinates) (M V : ℝ) :=
  (Y.prefixSites V).filter (fun i => M<Y.y (i+1)-Y.y i)

/-- At most one long gap can cross the right endpoint. -/
theorem long_gap_bound (Y : Ordinates) (M V : ℝ) (hM : 0<M) (hV : 0≤V) :
    ((Y.longGaps M V).card:ℝ) ≤ V/M+1 := by
  classical
  by_cases hp : (Y.prefixSites V).Nonempty
  · let m := (Y.prefixSites V).max' hp
    have hm : Y.y m ≤ V := (Y.mem_prefix _ _).mp (Finset.max'_mem _ _)
    let F := (Y.longGaps M V).erase m
    have hF : F ⊆ Finset.range m := by
      intro i hi
      obtain ⟨hi,hg⟩ := Finset.mem_erase.mp hi
      have hh := Finset.le_max' _ i (Finset.mem_filter.mp hg).1
      exact Finset.mem_range.mpr (lt_of_le_of_ne hh hi)
    have hsum : (F.card:ℝ)*M ≤ Y.y m-Y.y 0 := by
      calc _ = ∑ _i ∈ F,M := by simp
           _ ≤ ∑ i ∈ F,(Y.y (i+1)-Y.y i) := Finset.sum_le_sum (fun i hi =>
             (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2.le)
           _ ≤ ∑ i ∈ Finset.range m,(Y.y (i+1)-Y.y i) :=
             Finset.sum_le_sum_of_subset_of_nonneg hF fun i _ _ => sub_nonneg.mpr (Y.sorted (Nat.le_succ _))
           _ = _ := Finset.sum_range_sub Y.y m
    have hcard : (Y.longGaps M V).card ≤ F.card+1 := by
      by_cases hg : m ∈ Y.longGaps M V
      · exact (Finset.card_erase_add_one hg).symm.le
      · simp [F,Finset.erase_eq_of_notMem hg]
    have h' : (F.card:ℝ)≤V/M := (le_div_iff₀ hM).mpr (hsum.trans (by linarith [Y.positive 0]))
    linarith [show ((Y.longGaps M V).card:ℝ)≤F.card+1 by exact_mod_cast hcard]
  · have he : Y.longGaps M V = ∅ := by simp [longGaps,Finset.not_nonempty_iff_eq_empty.mp hp]
    simp only [he,Finset.card_empty,Nat.cast_zero]; positivity

theorem gap_to_pair (Y : Ordinates) (M δ V : ℝ) :
    (Y.badGaps δ V).card ≤ Y.defectCount M δ V + (Y.longGaps M V).card := by
  classical
  let P := (Y.badGaps δ V).filter (fun i => Y.y (i+1)-Y.y i≤M)
  have hsplit : (Y.badGaps δ V).card ≤ P.card+(Y.longGaps M V).card := by
    apply (Finset.card_filter_add_card_filter_not (s:=Y.badGaps δ V) (fun i => Y.y (i+1)-Y.y i≤M)).symm.le.trans
    apply Nat.add_le_add_left
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hb,hn⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1,lt_of_not_ge hn⟩
  apply hsplit.trans
  apply Nat.add_le_add_right
  change P.card ≤ ∑ i ∈ Y.prefixSites V,(Y.defectPartners M δ i).card
  calc P.card = ∑ _i ∈ P,1 := by simp
       _ ≤ ∑ i ∈ P,(Y.defectPartners M δ i).card := by
         apply Finset.sum_le_sum
         intro i hi
         obtain ⟨hb,hm⟩ := Finset.mem_filter.mp hi
         have hn : i+1∈Y.neighbors M i := (Y.mem_neighbors _ _ _).mpr
           ⟨by omega,by rwa [abs_of_nonneg (sub_nonneg.mpr (Y.sorted (Nat.le_succ _)))]⟩
         exact Finset.card_pos.mpr ⟨i+1,Finset.mem_filter.mpr ⟨hn,(Finset.mem_filter.mp hb).2⟩⟩
       _ ≤ _ := Finset.sum_le_sum_of_subset (fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)

theorem gapCondition_of_pair_decay (Y : Ordinates)
    (h : ∀ M τ : ℝ, 0<M → 0<τ → Tendsto (Y.defectDensity M τ) atTop (𝓝 0)) :
    Work2.Arithmetic.GapCondition Y := by
  intro τ hτ
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := 3/ε
  have hM : 0<M := by dsimp [M]; positivity
  have hsplit := (h M τ hM hτ).eventually_lt_const (show 0<ε/3 by positivity)
  filter_upwards [hsplit,eventually_gt_atTop (3/ε)] with V hV hlarge
  have hv : 0<V := hM.trans hlarge
  have hh := Y.gap_to_pair M τ V
  have hl := Y.long_gap_bound M V hM hv.le
  have hh' : ((Y.badGaps τ V).card:ℝ) ≤ (Y.defectCount M τ V:ℝ) + (Y.longGaps M V).card := by exact_mod_cast hh
  have h1 : V/M = V*ε/3 := by dsimp [M]; field_simp
  have h2 := (div_lt_iff₀ hv).mp hV
  have h3 := (div_lt_iff₀ hε).mp hlarge
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤Y.gapDensity τ V from div_nonneg (Nat.cast_nonneg _) hv.le)]
  apply (div_lt_iff₀ hv).mpr
  linarith

/-- A bounded exceptional part contributes a finite fixed number of pairs. -/
theorem gapCondition_of_no_late_defects (Y : Ordinates)
    (h : ∀ M τ : ℝ, 0<M → 0<τ → ∃ B : ℝ, ∀ i j : ℕ, B<Y.y i →
      |Y.y j-Y.y i|≤M → halfDist (Y.y j-Y.y i)<τ) :
    Work2.Arithmetic.GapCondition Y := by
  apply Y.gapCondition_of_pair_decay
  intro M τ hM hτ
  obtain ⟨B,hB⟩ := h M τ hM hτ
  have ht := tendsto_inv_atTop_zero.const_mul (Y.defectCount M τ B:ℝ)
  simp only [mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with V hV using (div_nonneg (Nat.cast_nonneg _) hV.le)
  · filter_upwards [eventually_gt_atTop (max 0 B)] with V hV
    have hv := (le_max_left 0 B).trans_lt hV
    change _ ≤ _ * V⁻¹
    rw [← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ hv.le
    apply Nat.cast_le.mpr
    unfold defectCount
    apply (Finset.sum_subset (s₁:=Y.prefixSites B) (s₂:=Y.prefixSites V) ?_ ?_).symm.le
    · intro i hi;exact (Y.mem_prefix _ _).mpr (((Y.mem_prefix _ _).mp hi).trans ((le_max_right 0 B).trans hV.le))
    · intro i hi hn
      have hiB := lt_of_not_ge (fun e => hn ((Y.mem_prefix _ _).mpr e))
      have he : Y.defectPartners M τ i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hn,hd⟩ := Finset.mem_filter.mp hj
        exact (not_le_of_gt (hB i j hiB ((Y.mem_neighbors _ _ _).mp hn).2)) hd
      simp [he]

/-- Absorption of the factor depending on k in the ordinary AH error. -/
theorem bounded_AH_index (x M e : ℝ) (k : ℤ) (hx : |x|≤M) (he : 0≤e) (hs : e≤1/4)
    (h : |x-(k:ℝ)/2| ≤ (|(k:ℝ)|+1)*e) : |(k:ℝ)| ≤ 4*M+1 := by
  have hh' := abs_sub_le ((k:ℝ)/2) x 0
  rw [sub_zero,sub_zero,abs_sub_comm ((k:ℝ)/2) x,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh'
  nlinarith [mul_nonneg (abs_nonneg (k:ℝ)) (sub_nonneg.mpr hs)]

#print axioms gapCondition_of_no_late_defects
#print axioms bounded_AH_index
end Work2.W10.Ordinates
