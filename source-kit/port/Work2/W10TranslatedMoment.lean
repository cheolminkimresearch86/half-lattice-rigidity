module

public import Work2.W10Moment

@[expose] public section

/-! The unit counting function of the full signed occurrence configuration. -/
noncomputable section
open Filter Finset Set MeasureTheory
open scoped Topology
namespace Work2.W10.Ordinates

def twoSidedCount (Y : Ordinates) (u : ℝ) : ℝ :=
  ((Y.unitSites u).card:ℝ) + (Y.unitSites (-u-1)).card

private def countWithin (Y : Ordinates) (B u : ℝ) : ℝ :=
  ∑ i ∈ Y.prefixSites B, (Set.Icc (Y.y i-1) (Y.y i)).indicator (fun _ => (1:ℝ)) u

private theorem countWithin_eq (Y : Ordinates) {B u : ℝ} (h : u+1≤B) :
    Y.countWithin B u = (Y.unitSites u).card := by
  classical
  have he : (Y.prefixSites B).filter (fun i => u∈Set.Icc (Y.y i-1) (Y.y i)) = Y.unitSites u := by
    ext i
    simp only [Finset.mem_filter,mem_prefix,Set.mem_Icc,mem_unitSites]
    constructor <;> intro hh
    · exact ⟨hh.2.2,by linarith [hh.2.1]⟩
    · exact ⟨hh.2.trans h,by linarith [hh.2],hh.1⟩
  rw [← he,Finset.natCast_card_filter]
  simp [countWithin,Set.indicator]

theorem integrable_twoSided_cubes (Y : Ordinates) (a b : ℝ) :
    IntervalIntegrable (fun u => (Y.twoSidedCount u)^3) volume a b := by
  classical
  let B := max (max a b+1) (-(min a b))
  let G (u : ℝ) := (Y.countWithin B u + Y.countWithin B (-u-1))^3
  have hc : Measurable (Y.countWithin B) := by
    unfold countWithin
    exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator measurableSet_Icc)
  have hG : Measurable G := (hc.add (hc.comp (measurable_id.neg.sub_const 1))).pow_const 3
  have hbnd (u : ℝ) : 0≤Y.countWithin B u ∧ Y.countWithin B u≤(Y.prefixSites B).card := by
    unfold countWithin
    constructor
    · apply Finset.sum_nonneg
      intro i hi
      simp only [Set.indicator];split <;> norm_num
    · calc _ ≤ ∑ _i ∈ Y.prefixSites B,(1:ℝ) := by
                apply Finset.sum_le_sum; intro i hi
                simp only [Set.indicator];split <;> norm_num
             _ = _ := by simp
  rw [intervalIntegrable_iff']
  apply (integrableOn_congr_fun (g:=G) ?_ measurableSet_uIcc).mpr
  · apply Measure.integrableOn_of_bounded (M:=(2*((Y.prefixSites B).card:ℝ))^3)
      (isCompact_uIcc.measure_lt_top.ne) hG.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro u
    have h1 := hbnd u
    have h2 := hbnd (-u-1)
    dsimp [G]
    rw [abs_of_nonneg (pow_nonneg (add_nonneg h1.1 h2.1) _)]
    exact pow_le_pow_left₀ (add_nonneg h1.1 h2.1) (by linarith [h1.2,h2.2]) _
  · intro u hu
    change min a b≤u ∧ u≤max a b at hu
    simp [G,twoSidedCount,Y.countWithin_eq (B:=B) (u:=u) (by dsimp [B]; linarith [le_max_left (max a b+1) (-(min a b)),hu.2]),
      Y.countWithin_eq (B:=B) (u:=-u-1) (by dsimp [B];linarith [le_max_right (max a b+1) (-(min a b)),hu.1])]

theorem neighbor_budget (Y : Ordinates)
    (hMom : ∃ C : ℝ, ∀ Z : ℝ, 1≤Z → (∫ u in (-Z)..Z, (Y.twoSidedCount u)^3) ≤ C*(Z+1))
    (M : ℝ) (hM : 0≤M) :
    ∃ C : ℝ, ∀ᶠ V : ℝ in atTop, (Y.pairMoment M V:ℝ)/V ≤ C := by
  obtain ⟨C,hC⟩ := Y.pairMoment_from_unit_cubes Y.twoSidedCount
    (fun t => le_add_of_nonneg_right (Nat.cast_nonneg _)) Y.integrable_twoSided_cubes hMom M hM
  exact ⟨C,(eventually_ge_atTop 1).mono (fun V hV => hC V hV)⟩

#print axioms neighbor_budget
end Work2.W10.Ordinates
