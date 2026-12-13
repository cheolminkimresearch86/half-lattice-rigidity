module
public import Work2.PrimeBlockFactor
@[expose] public section

/-! Summing singleton-only weights keeps exactly the discrete partition.
The empty label set contributes the empty product, which is one. -/
noncomputable section
open Finset Classical
namespace Work2.Arithmetic
local instance instSetoidSingletonOnly (A : Type*) [Finite A] : Fintype (Setoid A) :=
  Fintype.ofFinite _
local instance instQuotientSingletonOnly {A : Type*} [Finite A] (s : Setoid A) :
    Fintype (Quotient s) := Fintype.ofFinite _

theorem singleton_partition_iff {B : Type*} [Fintype B] (t : Setoid B) :
    (∀ c : Quotient t, Fintype.card (LabelBlock t c) = 1) ↔ t = ⊥ := by
  constructor
  · intro h
    apply Setoid.ext
    intro i j
    constructor
    · intro hij
      obtain ⟨k,hk⟩ := Fintype.card_eq_one_iff.mp (h (Quotient.mk t j))
      have hi := hk ⟨i,Quotient.sound hij⟩
      have hj := hk ⟨j,rfl⟩
      exact congrArg Subtype.val (hi.trans hj.symm)
    · intro hij
      change i = j at hij
      subst j
      exact t.refl i
  · rintro rfl c
    obtain ⟨i,rfl⟩ := Quotient.exists_rep c
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨i,rfl⟩,?_⟩
    intro j
    exact Subtype.ext (Quotient.exact j.property)

theorem singleton_total {B : Type*} [Fintype B] (f : B → ℂ) :
    (∑ t : Setoid B, ∏ c : Quotient t,
      (if Fintype.card (LabelBlock t c) = 1 then ∏ i : LabelBlock t c, f i.val else (0:ℂ))) =
        ∏ i, f i := by
  rw [sum_eq_single (⊥ : Setoid B)]
  · refine Eq.trans ?_ (Fintype.prod_fiberwise (Quotient.mk (⊥ : Setoid B)) f)
    apply prod_congr rfl
    intro c _
    exact ite_eq_left ((singleton_partition_iff _).mpr rfl c)
  · intro t _ ht
    have hn := mt (singleton_partition_iff t).mp ht
    push Not at hn
    obtain ⟨c,hc⟩ := hn
    exact prod_eq_zero (mem_univ c) (ite_eq_right hc)
  · simp

#print axioms singleton_partition_iff
#print axioms singleton_total
end Work2.Arithmetic
