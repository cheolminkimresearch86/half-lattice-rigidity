module

public import Work2.W13PartialMatching
public import Work2.W13SineTraceRelabel

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! The anchored centered multiplier is invariant under arbitrary changes
of labels. For two labels this uses the symmetry of the mixed covariance. -/
noncomputable section
open Finset Classical
namespace Work2.Arithmetic

local instance instSetoidCenteredRelabel (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _
local instance instQuotientCenteredRelabel {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) :=
  Fintype.ofFinite _

private theorem pair_relabel_two (h : Fin 2 ≃ Fin 2) (G : Fin 2 → ℝ → ℂ) :
    mixedPairCovariance (G (h 0)) (G (h 1)) = mixedPairCovariance (G 0) (G 1) := by
  have hn := h.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  have H : (h 0 = 0 ∧ h 1 = 1) ∨ (h 0 = 1 ∧ h 1 = 0) := by omega
  rcases H with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]
  · rw [a,b,mixedPairCovariance_symm]

theorem sine_centered_relabel {A B : Type*} [Fintype A] [Fintype B] (G : A → ℝ → ℂ)
    (hs : sineStrict G) (e : B ≃ A) : sineCenteredBlock (G ∘ e) = sineCenteredBlock G := by
  have he := Fintype.card_congr e
  by_cases hA : Fintype.card A = 2
  · have hB := he.trans hA
    let a := (Fintype.equivFinOfCardEq hA).symm
    let b := (Fintype.equivFinOfCardEq hB).symm
    rw [sine_centered_pair _ (hs.relabel e) hB, sine_centered_pair _ hs hA]
    have h := pair_relabel_two ((b.trans e).trans a.symm) (G ∘ a)
    simpa only [Equiv.trans_apply, Function.comp_apply, Equiv.apply_symm_apply] using h
  · rw [sine_centered_not_pair _ hs hA,
      sine_centered_not_pair _ (hs.relabel e) (fun h => hA (he.symm.trans h))]

theorem centered_selected {A : Type*} [Fintype A] (G : A → ℝ → ℂ) (S : Finset A)
    (b : A → ℝ) (hb : ∀ i, 0 ≤ b i) (ht : ∑ i,b i < 2)
    (hs : ∀ i, Function.support (G i) ⊆ Set.Icc (-b i) (b i)) :
    (∑ t : Setoid ↥S, ∏ c : Quotient t,
      sineCenteredBlock (fun i : LabelBlock t c => G i.val.val)) =
    sineFrequencyMoment (selectedFamily S G) := by
  let e := selectedIndex S
  unfold sineFrequencyMoment
  apply Fintype.sum_equiv (sinePartitionPullback e)
  intro t
  let r := sinePartitionPullback e t
  let k : Quotient r ≃ Quotient t := Quotient.congr e (fun _ _ => Iff.rfl)
  symm
  apply Fintype.prod_equiv k
  intro c
  let E : LabelBlock r c ≃ LabelBlock t (k c) :=
    e.subtypeEquiv (fun i => by
      change Quotient.mk r i = c ↔ Quotient.mk t (e i) = k c
      exact (k.injective.eq_iff).symm)
  let H := fun i : LabelBlock r c => selectedFamily S G i.val
  have hh : sineStrict H := sine_strict_block (selectedFamily S b) (selectedFamily S G)
    (fun _ => hb _) (selected_strict S b hb ht) (fun _ => hs _) r c
  have he : H ∘ E.symm = (fun i : LabelBlock t (k c) => G i.val.val) := by
    funext i
    obtain ⟨j,rfl⟩ := E.surjective i
    rw [Function.comp_apply, E.symm_apply_apply]
    rfl
  have h := sine_centered_relabel H hh E.symm
  rw [he] at h
  exact h.symm

#print axioms sine_centered_relabel
#print axioms centered_selected
end Work2.Arithmetic
