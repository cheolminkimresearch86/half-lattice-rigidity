import Zeta23.GammaFacts.Complete
import Zeta23.RvM.Statement
import W12CountTransport

/-! Application of the proved external RvM theorem on the actual zeta zeros. -/
namespace Work2.Arithmetic.CountBridge

theorem actual_sourceCount : SourceCount :=
  sourceCount_of_actual_rvm Zeta23.zetaSeam (Zeta23.RvM.riemannVonMangoldt Zeta23.gammaFacts)

theorem actual_normalizedCounting (rh : RiemannHypothesis) : Work2.Arithmetic.normalizedCounting :=
  normalizedCounting_of_source rh actual_sourceCount

#print axioms actual_sourceCount
#print axioms actual_normalizedCounting
end Work2.Arithmetic.CountBridge
