module

public import W12ActualCount
public import Work2.W12CountPhysical

@[expose] public section

namespace Work2.Arithmetic.CountBridge
theorem actual_signedCellGrowth (rh : RiemannHypothesis) :
    (Work2.Arithmetic.ordinates (actual_normalizedCounting rh)).SignedCellGrowth :=
  signedCellGrowth_of_source rh actual_sourceCount

#print axioms actual_signedCellGrowth
end Work2.Arithmetic.CountBridge
