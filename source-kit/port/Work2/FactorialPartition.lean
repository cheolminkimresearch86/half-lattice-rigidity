module

public import Work2.FourierTrace
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

/-! Inclusion-exclusion on the complete graph of label equalities. The summability
interface is deliberately about all ordinary tuples, including coincident sites. -/
noncomputable section
open Finset Classical
open scoped BigOperators
namespace Work2.Arithmetic

def edges (n : ℕ) : Finset (Fin n × Fin n) := univ.filter (fun p => p.1<p.2)
def eqWeight {L : Type*} {n : ℕ} (l : Fin n → L) (p : Fin n × Fin n) : ℂ :=
  if l p.1 = l p.2 then 1 else 0

theorem injection_weight {L : Type*} {n : ℕ} (l : Fin n → L) :
    (if Function.Injective l then (1:ℂ) else 0) = ∏ p ∈ edges n, (1-eqWeight l p) := by
  by_cases h : Function.Injective l
  · rw [if_pos h]
    symm
    apply Finset.prod_eq_one
    intro p hp
    have hl := (Finset.mem_filter.mp hp).2
    have hn : l p.1 ≠ l p.2 := fun eq => hl.ne (h eq)
    simp [eqWeight,hn]
  · rw [if_neg h]
    symm
    obtain ⟨a,b,hab,hn⟩ := Function.not_injective_iff.mp h
    rcases lt_or_gt_of_ne hn with ht|ht
    · exact Finset.prod_eq_zero (i:=(a,b)) (by simp [edges,ht]) (by simp [eqWeight,hab])
    · exact Finset.prod_eq_zero (i:=(b,a)) (by simp [edges,ht]) (by simp [eqWeight,hab])

def edgeTerm {L : Type*} {n : ℕ} (F : (Fin n → L) → ℂ) (S : Finset (Fin n × Fin n))
    (l : Fin n → L) : ℂ := ((-1:ℂ)^S.card * ∏ p ∈ S, eqWeight l p)*F l

theorem edgeTerm_norm {L : Type*} {n : ℕ} (F : (Fin n → L) → ℂ)
    (S : Finset (Fin n × Fin n)) (l : Fin n → L) : ‖edgeTerm F S l‖ ≤ ‖F l‖ := by
  have hw (p : Fin n × Fin n) : ‖eqWeight l p‖ ≤ 1 := by
    unfold eqWeight; split <;> simp
  have hh : (∏ p ∈ S, ‖eqWeight l p‖) ≤ (∏ _p ∈ S, (1:ℝ)) :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => hw p)
  unfold edgeTerm
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_prod]
  exact (mul_le_mul_of_nonneg_right (by simpa using hh) (norm_nonneg (F l))).trans_eq (one_mul _)

theorem pointwise_inclusion_exclusion {L : Type*} {n : ℕ} (F : (Fin n → L) → ℂ) (l : Fin n → L) :
    (if Function.Injective l then F l else 0) = ∑ S ∈ (edges n).powerset, edgeTerm F S l := by
  have hh := injection_weight l
  calc
    _ = (if Function.Injective l then (1:ℂ) else 0) * F l := by by_cases hinj : Function.Injective l <;> simp [hinj]
    _ = _ := by rw [hh, Finset.prod_sub, Finset.sum_mul]; simp [edgeTerm]

theorem inclusion_exclusion {L : Type*} {n : ℕ} (F : (Fin n → L) → ℂ) (hF : Summable F) :
    (∑' l : Fin n ↪ L, F l) =
      ∑ S ∈ (edges n).powerset, ∑' l : Fin n → L, edgeTerm F S l := by
  let e : (Fin n ↪ L) ≃ {l : Fin n → L // Function.Injective l} :=
    ⟨fun l => ⟨l,l.injective⟩, fun l => ⟨l.val,l.property⟩,fun _ => rfl,fun _ => rfl⟩
  have hsum (S : Finset (Fin n × Fin n)) : Summable (edgeTerm F S) :=
    Summable.of_norm_bounded hF.norm (edgeTerm_norm F S)
  calc
    _ = ∑' l : {l : Fin n → L // Function.Injective l}, F l.val := e.tsum_eq (fun l => F l.val)
    _ = ∑' l : Fin n → L, if Function.Injective l then F l else 0 := by
      apply (tsum_subtype (s:={l : Fin n → L | Function.Injective l}) F).trans
      apply tsum_congr
      intro l
      by_cases hl : Function.Injective l
      · rw [Set.indicator_of_mem hl,if_pos hl]
      · rw [Set.indicator_of_notMem hl,if_neg hl]
    _ = _ := by
      simp_rw [pointwise_inclusion_exclusion]
      exact Summable.tsum_finsetSum (fun S _ => hsum S)

end Work2.Arithmetic
