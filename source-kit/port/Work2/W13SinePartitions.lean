module
public import Work2.PrimePartition
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section
noncomputable section
open Finset Polynomial
namespace Work2.Arithmetic
local instance instSetoidW13Partitions (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _
local instance instQuotientW13Partitions {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _

/-- Count functions by the partition into equal fibers, then interpolate. -/
theorem sine_partition_counting_polynomial (A : Type*) [Fintype A] :
    (∑ s : Setoid A,descPochhammer ℝ (Fintype.card (Quotient s))) = X^(Fintype.card A) := by
  classical
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℝ))).mono
  rintro _ ⟨m,rfl⟩
  simp only [Set.mem_ofPred_eq,Polynomial.eval_finsetSum,Polynomial.eval_pow,Polynomial.eval_X,descPochhammer_eval_eq_descFactorial]
  have H : (∑ s : Setoid A,m.descFactorial (Fintype.card (Quotient s)))=m^(Fintype.card A) := by
    have hc := Nat.card_congr (patternEquiv A (Fin m))
    change Nat.card ((s : Setoid A) × (Quotient s ↪ Fin m)) = Nat.card (A→Fin m) at hc
    rw [Nat.card_sigma] at hc
    simpa only [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fun] using hc
  exact_mod_cast H

theorem sine_pochhammer_linear (n : ℕ) :
    (descPochhammer ℝ (n+1)).coeff 1 = (-1:ℝ)^n * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right ℝ (n+1),mul_sub,coeff_sub,coeff_mul_X]
    have h₀ : (descPochhammer ℝ (n+1)).coeff 0=0 := by
      simpa only [Polynomial.coeff_zero_eq_eval_zero] using (descPochhammer_ne_zero_eval_zero ℝ (Nat.succ_ne_zero n))
    rw [h₀,←Polynomial.C_eq_natCast,coeff_mul_C,ih,Nat.factorial_succ,pow_succ]
    push_cast
    ring

/-- Cancellation over the actual labeled partitions of a finite set. -/
theorem sine_cyclic_setoid_cancel (A : Type*) [Fintype A] (hA : 2≤Fintype.card A) :
    (∑ s : Setoid A,(-1:ℝ)^(Fintype.card (Quotient s)-1) * (Fintype.card (Quotient s)-1).factorial)=0 := by
  classical
  haveI : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have h := congrArg (fun p : ℝ[X] => p.coeff 1) (sine_partition_counting_polynomial A)
  simp only [finsetSum_coeff,coeff_X_pow,ite_eq_right (show 1≠Fintype.card A by omega)] at h
  rw [←h]
  apply sum_congr rfl
  intro s _
  letI : Nonempty (Quotient s) := ⟨Quotient.mk s (Classical.arbitrary A)⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α:=Quotient s))
  simp only [hk]
  exact (sine_pochhammer_linear k).symm
#print axioms sine_cyclic_setoid_cancel
end Work2.Arithmetic
