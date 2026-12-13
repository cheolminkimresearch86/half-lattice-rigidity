module

public import W14Arithmetic

@[expose] public section

/-! The near-zero annulus observation following Corollary 1, and the first
upper-density contrapositive from §6.3. All positive partner heights count. -/
noncomputable section
open Finset Filter Set Classical
open scoped Topology
namespace Work2.Arithmetic
open W10 CountBridge

theorem annulus_half_distance {x r d : ℝ} (hr : r < |x|) (hd : |x| ≤ d) :
    min r (1/2-d) ≤ halfDist x := by
  by_contra! hc
  obtain ⟨z,hz⟩ := (halfDist_lt _ _).mp hc
  obtain ⟨hzr,hzd⟩ := lt_min_iff.mp hz
  rcases lt_trichotomy z 0 with hn|hz|hp
  · have h : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    linarith [(abs_le.mp hd).1, (abs_lt.mp hzd).2]
  · subst z
    simp only [Int.cast_zero,zero_div,sub_zero] at hzr
    exact (not_lt.mpr hr.le) hzr
  · have h : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    linarith [(abs_le.mp hd).2, (abs_lt.mp hzd).1]

private theorem annulus_high (Y : Ordinates) (r d V : ℝ) :
    Y.shortCount d V ≤ Y.shortCount r V + Y.defectCount d (min r (1/2-d)) V := by
  unfold Ordinates.shortCount Ordinates.defectCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro j hj
  have hp := (Y.mem_neighbors d i j).mp hj
  rw [Finset.mem_union]
  by_cases hle : |Y.y j-Y.y i| ≤ r
  · exact Or.inl ((Y.mem_neighbors r i j).mpr ⟨hp.1,hle⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨hj,annulus_half_distance (lt_of_not_ge hle) hp.2⟩)

private theorem low_partner_union_bound (h : normalizedCounting) (V : ℝ)
    (s a b : Set ℝ) (hle : ∀ x ∈ s, x ∈ a ∨ x ∈ b) :
    lowPartnerCount h V s ≤ lowPartnerCount h V a + lowPartnerCount h V b := by
  unfold lowPartnerCount
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro p hp
  obtain ⟨hw,hg⟩ := Finset.mem_filter.mp hp
  rw [Finset.mem_union]
  rcases hle _ hg with ha|hb
  · exact Or.inl (Finset.mem_filter.mpr ⟨hw,ha⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨hw,hb⟩)

private theorem annulus_low (h : normalizedCounting) (r d V : ℝ) :
    lowPartnerCount h V (Icc (-d) d) ≤ lowPartnerCount h V (Icc (-r) r) +
      lowPartnerCount h V (W8.defectSet d (min r (1/2-d))) := by
  rw [← defectSet_eq]
  apply low_partner_union_bound
  intro x hx
  have hd : |x| ≤ d := abs_le.mpr hx
  by_cases hr : |x| ≤ r
  · exact Or.inl (abs_le.mp hr)
  · exact Or.inr ⟨hd,annulus_half_distance (lt_of_not_ge hr) hd⟩

/-- No ordering assumptions on the radii are needed for the inequality.
In the paper 0 < r < d < 1/2 ensures a strictly positive tolerance. -/
theorem full_annulus_bound (h : normalizedCounting) (r d : ℝ) {V : ℝ} (hV : 0<V) :
    fullShortDensity h d V - fullShortDensity h r V ≤
      fullDefectDensity h d (min r (1/2-d)) V := by
  rw [fullShortDensity,fullShortDensity,fullDefectDensity,← sub_div]
  apply div_le_div_of_nonneg_right _ hV.le
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr (annulus_high (ordinates h) r d V)
  have h2 := Nat.cast_le (α:=ℝ) |>.mpr (annulus_low h r d V)
  rw [Nat.cast_add] at h1 h2
  linarith only [h1,h2]

theorem actual_annulus_bound (rh : RiemannHypothesis) {r d V : ℝ} (hr : 0<r) (_hrd : r<d)
    (hd : d<1/2) (hV : 0<V) :
    let h := actual_normalizedCounting rh
    0 < min r (1/2-d) ∧ fullShortDensity h d V - fullShortDensity h r V ≤
      fullDefectDensity h d (min r (1/2-d)) V := by
  exact ⟨lt_min hr (sub_pos.mpr hd),full_annulus_bound _ r d hV⟩

theorem exceptional_gap_of_full_short (rh : RiemannHypothesis) {d : ℝ}
    (hd : 0<d) (hd' : d<1/2)
    (hu : 0 < Filter.limsup (fullShortDensity (actual_normalizedCounting rh) d) atTop) :
    ∃ τ : ℝ, 0<τ ∧ 0<Filter.limsup ((ordinates (actual_normalizedCounting rh)).gapDensity τ) atTop := by
  by_contra! hn
  have ht := (theorem_three rh (gapCondition_of_nonpos_upper _ hn)).1 d hd hd'
  simp [ht.limsup_eq] at hu

#check actual_annulus_bound
#check exceptional_gap_of_full_short
#print axioms full_annulus_bound
#print axioms actual_annulus_bound
#print axioms exceptional_gap_of_full_short
end Work2.Arithmetic
