module

public import Work2.PrimePartition

@[expose] public section

/-!
Selecting some blocks of a partition is equivalent to selecting a subset of the
labels and partitioning that subset and its complement independently. The labels
are kept even when their frequencies coincide. Empty selections are included.
-/
noncomputable section
open Finset Classical
namespace Work2.Arithmetic

local instance instSetoidW13SineSplit (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _
local instance instQuotientW13SineSplit {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _

variable {A : Type*} [Fintype A]

/-- All labels in the chosen blocks. -/
def sinePicked (s : Setoid A) (U : Finset (Quotient s)) : Finset A :=
  univ.filter fun i => Quotient.mk s i ∈ U

@[simp] theorem mem_sinePicked (s : Setoid A) (U : Finset (Quotient s)) (i : A) :
    i ∈ sinePicked s U ↔ Quotient.mk s i ∈ U := by
  simp [sinePicked]

/-- A partition, with some of its blocks marked. -/
abbrev SineMarked (A : Type*) := (s : Setoid A) × Finset (Quotient s)

/-- A subset and one partition on each side of its cut. -/
abbrev SineSides (A : Type*) [Fintype A] :=
  (S : Finset A) × Setoid ↥S × Setoid ↥(Sᶜ)

/-- Restrict a partition to a selected subset of its labels. -/
def sineRestrict (s : Setoid A) (S : Finset A) : Setoid ↥S :=
  Setoid.comap Subtype.val s

def sineSplit (p : SineMarked A) : SineSides A :=
  let S := sinePicked p.1 p.2
  ⟨S, sineRestrict p.1 S, sineRestrict p.1 Sᶜ⟩

/-- Use a disjoint sum of the two quotient spaces as the block labels. -/
def sineJoinLabel (q : SineSides A) (i : A) : Quotient q.2.1 ⊕ Quotient q.2.2 :=
  if hi : i ∈ q.1 then Sum.inl (Quotient.mk q.2.1 ⟨i,hi⟩)
  else Sum.inr (Quotient.mk q.2.2 ⟨i,mem_compl.mpr hi⟩)

def sineJoin (q : SineSides A) : Setoid A := Setoid.ker (sineJoinLabel q)

theorem sineJoin_split (s : Setoid A) (U : Finset (Quotient s)) :
    sineJoin (sineSplit ⟨s,U⟩) = s := by
  apply Setoid.ext
  intro i j
  change sineJoinLabel (sineSplit ⟨s,U⟩) i = sineJoinLabel (sineSplit ⟨s,U⟩) j ↔ s.r i j
  dsimp only [sineJoinLabel, sineSplit]
  by_cases hi : i ∈ sinePicked s U
  · by_cases hj : j ∈ sinePicked s U
    · rw [dite_eq_left hi, dite_eq_left hj, Sum.inl.injEq,
        Quotient.eq]
      rfl
    · rw [dite_eq_left hi, dite_eq_right hj]
      simp only [reduceCtorEq, false_iff]
      intro hij
      apply hj
      rw [mem_sinePicked, ← Quotient.sound hij]
      exact (mem_sinePicked _ _ _).mp hi
  · by_cases hj : j ∈ sinePicked s U
    · rw [dite_eq_right hi, dite_eq_left hj]
      simp only [reduceCtorEq, false_iff]
      intro hij
      apply hi
      rw [mem_sinePicked, Quotient.sound hij]
      exact (mem_sinePicked _ _ _).mp hj
    · rw [dite_eq_right hi, dite_eq_right hj, Sum.inr.injEq,
        Quotient.eq]
      rfl

theorem sineSplit_injective : Function.Injective (sineSplit (A := A)) := by
  rintro ⟨s,U⟩ ⟨t,V⟩ he
  have h : s = t := (sineJoin_split s U).symm.trans
    ((congrArg sineJoin he).trans (sineJoin_split t V))
  subst t
  have hS : sinePicked s U = sinePicked s V := congrArg Sigma.fst he
  suffices U = V by subst V; rfl
  ext c
  refine Quotient.inductionOn c ?_
  intro i
  rw [← mem_sinePicked, ← mem_sinePicked, hS]

private theorem sinePicked_join (S : Finset A) (t : Setoid ↥S) (u : Setoid ↥(Sᶜ)) :
    let s := sineJoin ⟨S,t,u⟩
    sinePicked s (S.image (Quotient.mk s)) = S := by
  intro s
  ext i
  rw [mem_sinePicked]
  refine ⟨?_, fun hi => mem_image_of_mem _ hi⟩
  intro hi
  obtain ⟨j, hj, hji⟩ := mem_image.mp hi
  have he : sineJoinLabel ⟨S,t,u⟩ j = sineJoinLabel ⟨S,t,u⟩ i := Quotient.exact hji
  by_contra h
  simp only [sineJoinLabel, dite_eq_left hj, dite_eq_right h, reduceCtorEq] at he

private theorem sineSplit_eq (s : Setoid A) (U : Finset (Quotient s)) (S : Finset A)
    (t : Setoid ↥S) (u : Setoid ↥(Sᶜ)) (h : sinePicked s U = S)
    (ht : sineRestrict s S = t) (hu : sineRestrict s Sᶜ = u) :
    sineSplit ⟨s,U⟩ = ⟨S,t,u⟩ := by
  subst S t u
  rfl

theorem sineSplit_surjective : Function.Surjective (sineSplit (A := A)) := by
  rintro ⟨S,t,u⟩
  let s := sineJoin ⟨S,t,u⟩
  refine ⟨⟨s,S.image (Quotient.mk s)⟩, sineSplit_eq _ _ _ _ _ (sinePicked_join S t u) ?_ ?_⟩
  · apply Setoid.ext
    intro i j
    change sineJoinLabel ⟨S,t,u⟩ i.val = sineJoinLabel ⟨S,t,u⟩ j.val ↔ t.r i j
    simp only [sineJoinLabel, dite_eq_left i.property, dite_eq_left j.property, Sum.inl.injEq, Quotient.eq]
  · apply Setoid.ext
    intro i j
    change sineJoinLabel ⟨S,t,u⟩ i.val = sineJoinLabel ⟨S,t,u⟩ j.val ↔ u.r i j
    simp only [sineJoinLabel, dite_eq_right (mem_compl.mp i.property), dite_eq_right (mem_compl.mp j.property),
      Sum.inr.injEq, Quotient.eq]

def sineSplitEquiv (A : Type*) [Fintype A] : SineMarked A ≃ SineSides A :=
  Equiv.ofBijective sineSplit ⟨sineSplit_injective, sineSplit_surjective⟩

/-- Each block of a restriction to a union of blocks comes from one selected block. -/
theorem sineRestrict_card (s : Setoid A) (S : Finset A) (U : Finset (Quotient s))
    (h : ∀ i : A, i ∈ S ↔ Quotient.mk s i ∈ U) :
    Fintype.card (Quotient (sineRestrict s S)) = U.card := by
  let g : ↥S → ↥U := fun i => ⟨Quotient.mk s i.val, (h i.val).mp i.property⟩
  let f : Quotient (sineRestrict s S) → ↥U :=
    Quotient.lift g (fun _ _ e => Subtype.ext (Quotient.sound e))
  have hf : Function.Bijective f := by
    constructor
    · intro c d
      refine Quotient.inductionOn₂ c d ?_
      intro i j hij
      have hg : Quotient.mk s i.val = Quotient.mk s j.val := congrArg Subtype.val (show g i = g j from hij)
      have he : s.r i.val j.val := Quotient.exact hg
      exact Quotient.sound he
    · rintro ⟨c,hc⟩
      obtain ⟨i,rfl⟩ := Quotient.exists_rep c
      exact ⟨Quotient.mk _ ⟨i, (h i).mpr hc⟩,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).trans (Fintype.card_coe U)

/-- General weighted regrouping. The left and right block counts may have
different weights and no division by the number of blocks is used. -/
theorem sine_split_regroup (w : Finset A → ℝ) (a b : ℕ → ℝ) :
    (∑ s : Setoid A, ∑ U : Finset (Quotient s), w (sinePicked s U) * a U.card * b Uᶜ.card) =
      ∑ S : Finset A, w S * (∑ t : Setoid ↥S, a (Fintype.card (Quotient t))) *
        (∑ u : Setoid ↥(Sᶜ), b (Fintype.card (Quotient u))) := by
  let W : SineSides A → ℝ := fun q =>
    w q.1 * a (Fintype.card (Quotient q.2.1)) * b (Fintype.card (Quotient q.2.2))
  calc
    _ = ∑ p : SineMarked A, W (sineSplitEquiv A p) := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro U _
      have h := sineRestrict_card s (sinePicked s U) U (mem_sinePicked s U)
      have hc := sineRestrict_card s (sinePicked s U)ᶜ Uᶜ (by
        intro i
        rw [mem_compl, mem_compl, mem_sinePicked])
      change _ = w (sinePicked s U) * a (Fintype.card (Quotient (sineRestrict s (sinePicked s U)))) *
        b (Fintype.card (Quotient (sineRestrict s (sinePicked s U)ᶜ)))
      rw [h, hc]
    _ = ∑ q : SineSides A, W q := (sineSplitEquiv A).sum_comp W
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro S _
      rw [Fintype.sum_prod_type]
      rw [Finset.mul_sum _ _ (w S), Finset.sum_mul]
      apply sum_congr rfl
      intro t _
      rw [Finset.mul_sum]

#print axioms sineSplitEquiv
#print axioms sineRestrict_card
#print axioms sine_split_regroup
end Work2.Arithmetic
