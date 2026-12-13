module
public import Work2.W13SineDiagram
public import Work2.Sine
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section

/-! The physical integral of a signed permutation diagram. -/
noncomputable section
open Equiv Finset Classical MeasureTheory
namespace Work2.Arithmetic

local instance instQuotientSineDiagramIntegral {A : Type*} [Finite A] (s : Setoid A) :
    Fintype (Quotient s) := Fintype.ofFinite _

/-- One term of the determinant expansion after identifying the labels in
each block. Distinct blocks have independent integration coordinates. -/
def sineDiagramIntegral {A : Type*} [Fintype A] (f : A → ℝ → ℂ) (d : SineDiagram A) : ℂ :=
  ((d.2.sign : ℤ) : ℂ) *
    ∫ y : Quotient d.1 → ℝ, (∏ i, f i (y (Quotient.mk d.1 i))) *
      ∏ c, (sineKernel (y (d.2 c) - y c) : ℂ)

end Work2.Arithmetic
