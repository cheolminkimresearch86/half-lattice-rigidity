module

public import W14LargeProbe
public import Work2.W14TensorProbes

@[expose] public section

/-! A rational margin and finite grid for the remaining large-epsilon test. -/
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.Model Work2.Cutoffs Work2.W8

theorem largePaperTest_margin :
    ∀ ξ ∈ Function.support (fourier largePaperTest), bandwidth ξ ≤ 2-((1/2:ℚ):ℝ) := by
  intro ξ h
  apply (width_anchoredPair largePaperAnchor smallPairTest
    (paperAnchor_band (d:=((1/4:ℚ):ℝ)) (by norm_num)) smallPairTest_band ξ h).trans
  norm_num

theorem largePaperTest_cell_rate (E : ℕ) (hE : 0<E) :
    TensorCellRate largePaperTest largePaperK (1/2) E :=
  tensor_cell_rate _ largePaperK_nonneg largePaperTest_decay (by norm_num) largePaperTest_margin E hE

theorem largePaperTest_grid_accuracy (h : normalizedCounting) {B ε : ℚ} (he : 0<ε)
    {T : ℝ} (hT : 1<T) (hB : physicalMeanWeight h 2 T ≤ (B:ℝ))
    (hg : GridAccuracy h 2 largePaperK (1/2) (gridPrecisionQ 2 largePaperK B ε) T) :
    ‖physicalTest h largePaperTest T - sineTest largePaperTest‖ ≤ (ε:ℝ)/4 :=
  grid_physical_accuracy h _ largePaperK_nonneg largePaperTest_decay
    (by norm_num) largePaperTest_margin he hT hB hg

#print axioms largePaperTest_margin
#print axioms largePaperTest_cell_rate
#print axioms largePaperTest_grid_accuracy
end Work2.Arithmetic.CountBridge
