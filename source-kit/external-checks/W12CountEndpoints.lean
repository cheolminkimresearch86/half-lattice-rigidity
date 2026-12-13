module

public import W12CumulativeRvM
public import W12ActualSignedCells
public import Work2.W12CountTotal

@[expose] public section

/-! Arithmetic count statements at the migrated Work2 declarations. -/
noncomputable section
open Set Filter
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic

theorem actual_countedAtHeight (rh : RiemannHypothesis) {T : ℝ} (hT : 1≤T) :
    countedAtHeight T=(Zeta23.Ncount 0 T:ℝ) := by
  rw [countedAtHeight_eq_strip rh hT,stripCount_eq_Ncount]

theorem actual_work2_cumulative_log_remainder (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ T : ℝ in atTop,
      |countedAtHeight T-T/(2*Real.pi)*Real.log (T/(2*Real.pi*Real.exp 1))|≤K*Real.log T := by
  obtain ⟨K,hK,h⟩ := actual_cumulative_log_remainder
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with T hT hT1
  rwa [actual_countedAtHeight rh hT1,←countMain_printed (zero_lt_one.trans_le hT1)]

theorem actual_endpoint_cells (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0≤C ∧ ∀ {a b V r : ℝ}, 0≤V → 0≤r → b-a≤r → |a|≤V+r →
      (((ordinates (actual_normalizedCounting rh)).signedClosed a b).card:ℝ)≤
        8*C*(1+r)^2*(1+Real.log (2+V)) :=
  endpoint_count_of_source rh actual_sourceCount

theorem actual_physical_cells (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0≤C ∧ ∀ u : ℝ,
      ((physicalClosedCell (actual_normalizedCounting rh) u).card:ℝ) ≤ C*(1+Real.log (2+|u|)) :=
  physical_cells_of_source rh actual_sourceCount

theorem actual_scaled_far_cells (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0≤C ∧ ∀ {a T s : ℝ}, 1≤a → 0<T → s∈Icc (T/2) (3*T) →
      ∀ j : ℤ, a*T/4≤|(j:ℝ)+1/2| →
        ((scaledPhysicalCell (actual_normalizedCounting rh) a s j).card:ℝ)≤C*(1+Real.log (2+|(j:ℝ)|)) :=
  physical_far_of_source rh actual_sourceCount

#print axioms actual_countedAtHeight
#print axioms actual_work2_cumulative_log_remainder
#print axioms actual_endpoint_cells
#print axioms actual_physical_cells
#print axioms actual_scaled_far_cells
end Work2.Arithmetic.CountBridge
