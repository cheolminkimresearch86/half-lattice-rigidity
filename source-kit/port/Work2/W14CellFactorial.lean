module
public import Work2.W9PhysicalTuples
public import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section

/-! A pointwise moment bound from a nonnegative factorial test. The cell
contains occurrence labels, including distinct indices at equal heights. -/
noncomputable section
open Finset Set MeasureTheory Filter
namespace Work2.Arithmetic
open Model W10

theorem scaled_cell_factorial {n : ℕ} (h : normalizedCounting) {T : ℝ} (ht : 1<T)
    (s : ℝ) (F : SchwartzMap (Model.Coordinates n) ℂ)
    (hF : ∀ x, 0 ≤ (F x).re)
    (hl : ∀ x, (∀ i, x i ∈ Set.Ico (0:ℝ) 1) → (1/2:ℝ)^n ≤ (F x).re) :
    ((scaledPhysicalCell h (Real.log T/(2*Real.pi)) s 0).card:ℝ)^n ≤
      (2*n:ℝ)^n + 4^n*(physicalTuple h F T s).re := by
  classical
  let S := scaledPhysicalCell h (Real.log T/(2*Real.pi)) s 0
  let e := Function.Embedding.subtype (·∈S)
  let E (l : Fin n ↪ S) := l.trans e
  have hE : Function.Injective E := by
    intro a b h
    apply Function.Embedding.ext
    intro i
    exact e.injective (DFunLike.congr_fun h i)
  have hnear (p : S) : linearLocation h T s (e p) ∈ Ico (0:ℝ) 1 := by
    have he : linearLocation h T s (e p) =
        (Real.log T/(2*Real.pi))*(fullSignedHeight h p.val - s) := by
      change linearLocation h T s p.val = _
      unfold linearLocation physical
      ring
    rw [he]
    have hp := p.property
    unfold S scaledPhysicalCell at hp
    simpa only [Int.cast_zero,zero_add] using (Finset.mem_filter.mp hp).2
  let W (l : Fin n ↪ FullSigned) := (F (fun i => linearLocation h T s (l i))).re
  obtain ⟨K,hK,hdec⟩ := schwartz_product_decay F 4
  have hsum := (all_tuple_bound _ F hK hdec (physical_weight_summable h (Real.log_pos ht) s)).1
  have hW : Summable W := (Complex.reCLM.hasSum hsum.hasSum).summable
  have hsmall (l : Fin n ↪ S) : (1/2:ℝ)^n ≤ W (E l) := hl _ (fun i => hnear (l i))
  have hb := Summable.tsum_le_tsum_of_inj (f := fun _ : Fin n ↪ S => (1/2:ℝ)^n)
    (g:=W) E hE (fun _ _ => hF _) hsmall (hasSum_fintype _).summable hW
  have hlow : (S.card.descFactorial n:ℝ)*(1/2:ℝ)^n ≤ (physicalTuple h F T s).re := by
    unfold physicalTuple tupleSum
    rw [Complex.re_tsum hsum]
    simpa [tsum_fintype,Fintype.card_embedding_eq,W] using hb
  have hbound : (S.card:ℝ)^n ≤ (2*n:ℝ)^n + 2^n*(S.card.descFactorial n:ℝ) := by
    by_cases hn : S.card ≤ 2*n
    · have hh : (S.card:ℝ) ≤ 2*n := by exact_mod_cast hn
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hh n).trans (le_add_of_nonneg_right (by positivity))
    · have hk : S.card ≤ 2*(S.card+1-n) := by omega
      have hnat : S.card^n ≤ 2^n*S.card.descFactorial n := (Nat.pow_le_pow_left hk n).trans (by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _))
      have h1 : (S.card:ℝ)^n ≤ 2^n*(S.card.descFactorial n:ℝ) := by exact_mod_cast hnat
      exact h1.trans (le_add_of_nonneg_left (by positivity))
  apply hbound.trans
  apply add_le_add_right
  calc
    _ = (4:ℝ)^n*((S.card.descFactorial n:ℝ)*(1/2:ℝ)^n) := by
      rw [mul_comm (S.card.descFactorial n:ℝ), ←mul_assoc, ←mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

#check scaled_cell_factorial
#print axioms scaled_cell_factorial
end Work2.Arithmetic
