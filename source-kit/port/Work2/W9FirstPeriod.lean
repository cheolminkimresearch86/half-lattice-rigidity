module

public import Work2.W9SchwartzTransfer

@[expose] public section

/-! The canonical signed and periodic correlation definitions both satisfy the
unrestricted one-point relation. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace Work2.Arithmetic
open Model

theorem periodic_first_limit (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (F : SchwartzMap (Coordinates 1) ℂ) : Tendsto (perTest F) atTop (𝓝 (sineTest F)) :=
  periodic_limit_of_signed h hg F (signed_first_limit h hg F)

#print axioms signed_first_limit
#print axioms periodic_first_limit
end Work2.Arithmetic
