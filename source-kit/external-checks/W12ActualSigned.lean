module

public import W12ActualCount
public import Work2.W12SignedTerminal

@[expose] public section
namespace Work2.Arithmetic.Weil.Native

noncomputable def actualSignedEquiv (rh : RiemannHypothesis) :
    FullSigned ≃ Σ z : Zeta23.zetaZeroConfig.carrier, Fin (Zeta23.zetaZeroConfig.mult z) :=
  fullSignedEquiv (CountBridge.actual_normalizedCounting rh) rh

theorem actualSignedEquiv_height (rh : RiemannHypothesis) (p : FullSigned) :
    (actualSignedEquiv rh p).1.val.im=fullSignedHeight (CountBridge.actual_normalizedCounting rh) p :=
  fullSignedEquiv_height _ _ _

#print axioms actualSignedEquiv
#print axioms actualSignedEquiv_height
end Work2.Arithmetic.Weil.Native
