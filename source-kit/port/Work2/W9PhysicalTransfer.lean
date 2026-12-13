module

public import Work2.W9SignedPhysical
public import Work2.W9SchwartzTransfer

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Work2.Arithmetic
open Model W10

theorem periodic_limit_of_physical {n : ℕ} (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (F : SchwartzMap (Coordinates n) ℂ) (hm : UniformPhysicalMoment h n) {z : ℂ}
    (ht : Tendsto (physicalTest h F) atTop (𝓝 z)) : Tendsto (perTest F) atTop (𝓝 z) :=
  periodic_limit_of_signed h hg F (signed_limit_of_physical h hg F hm ht)

#print axioms periodic_limit_of_physical
end Work2.Arithmetic
