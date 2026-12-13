module
public import Work2.W9ExplicitAssembly
public import Work2.W9PhysicalTuples
public import Work2.PrimePartition
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
@[expose] public section

/-! Exact occurrence-partition expansion of the physical ordinary moment.
Labels remain distinct even at a common ordinate. -/
noncomputable section
open Finset Classical MeasureTheory
namespace Work2.Arithmetic
open W10
local instance instOccPartition (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _
local instance instOccQuotient {A : Type*} [Finite A] (s : Setoid A) :
    Fintype (Quotient s) := Fintype.ofFinite _

private theorem product_hasSum_fin {L : Type*} {n : ℕ}
    (f : Fin n → L → ℂ) (hf : ∀ i, Summable (f i)) :
    HasSum (fun q : Fin n → L => ∏ i, f i (q i)) (∏ i, ∑' l, f i l) := by
  induction n with
  | zero => simpa using! (hasSum_fintype (fun q : Fin 0 → L => ∏ i, f i (q i)))
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => L)
    apply e.hasSum_iff.mp
    have h := ih (fun i => f i.succ) (fun i => hf _)
    have hs := summable_mul_of_summable_norm (hf 0).norm h.summable.norm
    have hprod := ((hf 0).hasSum.mul_eq h hs.hasSum).symm ▸ hs.hasSum
    simpa [e, Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv] using! hprod

theorem occurrence_product_hasSum {A L : Type*} [Fintype A]
    (f : A → L → ℂ) (hf : ∀ i, Summable (f i)) :
    HasSum (fun q : A → L => ∏ i, f i (q i)) (∏ i, ∑' l, f i l) := by
  let e := (Fintype.equivFin A).symm
  apply (e.arrowCongr (Equiv.refl L)).hasSum_iff.mp
  have h := product_hasSum_fin (fun i => f (e i)) (fun i => hf _)
  rw [←e.prod_comp (fun i => ∑' l, f i l)]
  convert! h using 1
  funext q
  rw [Function.comp_apply,←e.prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  change f (e i) (q (e.symm (e i))) = _
  rw [e.symm_apply_apply]

/-- Partition by equality of the occurrence indices, not equality of locations. -/
theorem ordinary_occurrence_partition {A L : Type*} [Fintype A]
    (f : A → L → ℂ) (hf : ∀ i, Summable (f i)) :
    (∏ i, ∑' l, f i l) =
      ∑ s : Setoid A, ∑' q : Quotient s ↪ L, ∏ i, f i (q (Quotient.mk s i)) := by
  let e := patternEquiv A L
  have h := e.hasSum_iff.mpr (occurrence_product_hasSum f hf)
  rw [← h.tsum_eq,h.summable.tsum_sigma,tsum_fintype]
  rfl

variable {A : Type} [Fintype A]

def physicalFactorial (h : normalizedCounting) (g : A → SchwartzMap ℝ ℂ) (T s : ℝ) : ℂ :=
  ∑' q : A ↪ FullSigned, ∏ i, g i (linearLocation h T s (q i))

def physicalDiagonal (h : normalizedCounting) (g : A → SchwartzMap ℝ ℂ) (r : Setoid A)
    (T s : ℝ) : ℂ :=
  ∑' q : Quotient r ↪ FullSigned, ∏ i, g i (linearLocation h T s (q (Quotient.mk r i)))

theorem physical_ordinary_partition (h : normalizedCounting) (g : A → SchwartzMap ℝ ℂ)
    {T : ℝ} (ht : 1 < T) (s : ℝ) :
    (∏ i,physicalZeroStatistic h (g i) s T) = ∑ r : Setoid A, physicalDiagonal h g r T s := by
  have he (p : FullSigned) : (Real.log T/(2*Real.pi))*(fullSignedHeight h p-s) =
      linearLocation h T s p := by unfold linearLocation physical; ring
  have hsum (i : A) := physical_zero_summable h (g i) (Real.log_pos ht) s
  unfold physicalZeroStatistic physicalDiagonal
  simp_rw [he] at hsum ⊢
  exact ordinary_occurrence_partition _ hsum

def occBotEquiv (A : Type) : A ≃ Quotient (⊥ : Setoid A) :=
  Equiv.ofBijective (Quotient.mk _) ⟨fun _ _ h => Quotient.exact h, Quotient.mk_surjective⟩

theorem physicalDiagonal_bot (h : normalizedCounting) (g : A → SchwartzMap ℝ ℂ) (T s : ℝ) :
    physicalDiagonal h g ⊥ T s = physicalFactorial h g T s :=
  ((occBotEquiv A).symm.embeddingCongr (Equiv.refl FullSigned)).tsum_eq
    (fun q : A ↪ FullSigned => ∏ i, g i (linearLocation h T s (q i)))

theorem occurrence_quotient_lt {r : Setoid A} (hr : r ≠ ⊥) :
    Fintype.card (Quotient r) < Fintype.card A := by
  apply Fintype.card_lt_of_surjective_not_injective (Quotient.mk r) Quotient.mk_surjective
  intro hi
  apply hr
  apply Setoid.ext
  intro a b
  exact ⟨fun h => hi (Quotient.sound h),fun h => show r.r a b from (show a = b from h) ▸ r.refl _⟩

#print axioms ordinary_occurrence_partition
#print axioms physical_ordinary_partition
#print axioms physicalDiagonal_bot
#print axioms occurrence_quotient_lt
end Work2.Arithmetic
