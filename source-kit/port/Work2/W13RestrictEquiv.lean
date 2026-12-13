module
public import Work2.W13SineSplit
public import Work2.PrimeBlockFactor
@[expose] public section

/-! Canonical block and fiber bijections for a union of whole blocks.
The map on fibers preserves original labels definitionally. -/
noncomputable section
open Finset Classical
namespace Work2.Arithmetic

local instance instQuotientRestrictEquiv {A : Type*} [Finite A] (s : Setoid A) :
    Fintype (Quotient s) := Fintype.ofFinite _

variable {A : Type*} [Fintype A] (s : Setoid A) (S : Finset A) (U : Finset (Quotient s))
  (h : ∀ i : A, i ∈ S ↔ Quotient.mk s i ∈ U)

def restrictBlocks (h : ∀ i : A, i ∈ S ↔ Quotient.mk s i ∈ U) :
    Quotient (sineRestrict s S) ≃ ↥U := by
  let g : ↥S → ↥U := fun i => ⟨Quotient.mk s i.val, (h i.val).mp i.property⟩
  let f : Quotient (sineRestrict s S) → ↥U :=
    Quotient.lift g (fun _ _ e => Subtype.ext (Quotient.sound e))
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨?_,(sineRestrict_card s S U h).trans (Fintype.card_coe U).symm⟩)
  intro c d
  refine Quotient.inductionOn₂ c d ?_
  intro i j hij
  have hg : Quotient.mk s i.val = Quotient.mk s j.val :=
    congrArg Subtype.val (show g i = g j from hij)
  have he : s.r i.val j.val := Quotient.exact hg
  exact Quotient.sound he

theorem restrictBlocks_mk (i : ↥S) :
    (restrictBlocks s S U h (Quotient.mk _ i)).val = Quotient.mk s i.val := rfl

def restrictFiber (c : Quotient (sineRestrict s S)) :
    LabelBlock (sineRestrict s S) c ≃ LabelBlock s (restrictBlocks s S U h c).val where
  toFun i := ⟨i.val.val, (restrictBlocks_mk s S U h i.val).symm.trans
    (congrArg (fun d => (restrictBlocks s S U h d).val) i.property)⟩
  invFun i :=
    let j : ↥S := ⟨i.val,(h i.val).mpr (by rw [i.property]; exact (restrictBlocks s S U h c).property)⟩
    ⟨j,(restrictBlocks s S U h).injective (Subtype.ext
      ((restrictBlocks_mk s S U h j).trans i.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem restrictFiber_val (c : Quotient (sineRestrict s S)) (i : LabelBlock (sineRestrict s S) c) :
    (restrictFiber s S U h c i).val = i.val.val := rfl

#print axioms restrictBlocks
#print axioms restrictFiber
end Work2.Arithmetic
