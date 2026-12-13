import W12CountTransport
import Zeta23.Statement.SeamClosed

namespace Work2.Arithmetic.CountBridge

theorem normalizedCounting_of_zeta23 (rh : RiemannHypothesis)
    (h : Zeta23.RiemannVonMangoldt Zeta23.zetaZeroConfig) : Work2.Arithmetic.normalizedCounting :=
  normalizedCounting_of_source rh (sourceCount_of_actual_rvm Zeta23.zetaSeam h)

#print axioms normalizedCounting_of_zeta23
end Work2.Arithmetic.CountBridge
