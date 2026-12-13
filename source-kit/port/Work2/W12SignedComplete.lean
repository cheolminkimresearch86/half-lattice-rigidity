module

public import Work2.W12EulerCentral
public import Work2.W12SignedZeta
public import Zeta23.Statement.SeamClosed

@[expose] public section

/-! Each physical signed positive occurrence corresponds to exactly one true strip-zero copy. -/
noncomputable section
namespace Work2.Arithmetic.Weil.Native

def signedPhysicalEquiv (rh : RiemannHypothesis) :
    PhysicalSigned ≃ Σ z : Zeta23.zetaZeroConfig.carrier, Fin (Zeta23.zetaZeroConfig.mult z) :=
  signedPositiveCopies Work2.Arithmetic.Weil.central_nonzero_by_zeta23 rh

theorem signedPhysicalEquiv_height (rh : RiemannHypothesis) (p : PhysicalSigned) :
    (signedPhysicalEquiv rh p).1.val.im =
      if p.1 then zetaHeight p.2.val else -zetaHeight p.2.val :=
  signedPositiveCopies_height _ _ _

#print axioms signedPhysicalEquiv
#print axioms signedPhysicalEquiv_height
end Work2.Arithmetic.Weil.Native
