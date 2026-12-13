module

public import Work2.W12IndexedSigned
public import Work2.ArithmeticPhysicalBase

@[expose] public section

/-! Actual Work2 signed occurrences, including both signs of the low-height copies and
the ordered multiplicity copies above height one, biject with the true Zeta23 carrier. -/
noncomputable section
namespace Work2.Arithmetic.Weil.Native

def fullSignedEquiv (h : normalizedCounting) (rh : RiemannHypothesis) :
    FullSigned ≃ Σ z : Zeta23.zetaZeroConfig.carrier, Fin (Zeta23.zetaZeroConfig.mult z) :=
  indexedEquiv (occurrenceOrder h).toEquiv rh

theorem fullSignedEquiv_height (h : normalizedCounting) (rh : RiemannHypothesis) (p : FullSigned) :
    (fullSignedEquiv h rh p).1.val.im = fullSignedHeight h p :=
  indexedEquiv_height (occurrenceOrder h).toEquiv rh p

#print axioms fullSignedEquiv
#print axioms fullSignedEquiv_height
end Work2.Arithmetic.Weil.Native
