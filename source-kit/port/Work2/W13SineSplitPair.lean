module

public import Work2.W13SineSplitCancel

@[expose] public section

/-! At second order the two singleton cuts survive, yielding the covariance term. -/
noncomputable section
open Finset Classical
namespace Work2.Arithmetic

local instance instSetoidW13SineSplitPair (A : Type*) [Finite A] : Fintype (Setoid A) :=
  Fintype.ofFinite _
local instance instQuotientW13SineSplitPair {A : Type*} [Finite A] (s : Setoid A) :
    Fintype (Quotient s) := Fintype.ofFinite _

/-- A singleton label has one partition and one cyclic ordering. -/
theorem sine_cyclic_setoid_unit (A : Type*) [Fintype A] (hA : Fintype.card A = 1) :
    (∑ s : Setoid A, (-1:ℝ)^(Fintype.card (Quotient s)-1) *
      (Fintype.card (Quotient s)-1).factorial) = 1 := by
  obtain ⟨h⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hA
  let _ : Unique A := h
  rw [sum_eq_single (⊥ : Setoid A)]
  · simp
  · intro s _ hs
    exfalso
    apply hs
    apply Setoid.ext
    intro i j
    rw [Subsingleton.elim j i]
    exact iff_of_true (s.refl i) ((⊥ : Setoid A).refl i)
  · simp

variable {A : Type*} [Fintype A]

/-- For two labels only the two complementary singleton selections survive. -/
theorem sine_split_pair_weighted (w : Finset A → ℝ) (hA : Fintype.card A = 2) :
    (∑ s : Setoid A, ∑ U : Finset (Quotient s),
      w (sinePicked s U) * ((-1:ℝ)^(U.card-1) * (U.card-1).factorial) *
        ((-1:ℝ)^(Uᶜ.card-1) * (Uᶜ.card-1).factorial)) = ∑ i : A, w {i} := by
  let a : ℕ → ℝ := fun n => (-1:ℝ)^(n-1) * (n-1).factorial
  rw [sine_split_regroup w a a]
  symm
  apply Fintype.sum_of_injective (fun i : A => ({i} : Finset A)) Finset.singleton_injective
  · intro S hs
    have hne : S.card ≠ 1 := by
      intro h
      obtain ⟨i,hi⟩ := card_eq_one.mp h
      exact hs ⟨i,hi.symm⟩
    by_cases h : 2 ≤ Fintype.card ↥S
    · have hz : (∑ t : Setoid ↥S, a (Fintype.card (Quotient t))) = 0 :=
        sine_cyclic_setoid_cancel _ h
      rw [hz, mul_zero, zero_mul]
    · have hc : 2 ≤ Fintype.card ↥(Sᶜ) := by
        rw [Fintype.card_coe] at h ⊢
        have := S.card_add_card_compl
        omega
      have hz : (∑ u : Setoid ↥(Sᶜ), a (Fintype.card (Quotient u))) = 0 :=
        sine_cyclic_setoid_cancel _ hc
      rw [hz, mul_zero]
  · intro i
    have ht : Fintype.card ↥({i} : Finset A) = 1 := by rw [Fintype.card_coe, card_singleton]
    have hu : Fintype.card ↥(({i} : Finset A)ᶜ) = 1 := by
      rw [Fintype.card_coe, card_compl, hA, card_singleton]
    rw [show (∑ t : Setoid ↥({i} : Finset A), a (Fintype.card (Quotient t))) = 1 from
          sine_cyclic_setoid_unit _ ht,
        show (∑ u : Setoid ↥(({i} : Finset A)ᶜ), a (Fintype.card (Quotient u))) = 1 from
          sine_cyclic_setoid_unit _ hu, mul_one, mul_one]

/-- Signed range contribution of the two-label sine cumulant, before the
overall subtraction of range from the unit length of the Fourier band. -/
theorem sine_averaged_range_pair (x : A → ℝ) (hA : Fintype.card A = 2)
    (hz : ∑ i, x i = 0) :
    (∑ s : Setoid A, ∑ U : Finset (Quotient s),
      |∑ c ∈ U, ∑ i : A with Quotient.mk s i = c, x i| *
        (U.card-1).factorial * Uᶜ.card.factorial *
        (-1:ℝ)^(Fintype.card (Quotient s)-1) / Fintype.card (Quotient s)) =
        -(1/2:ℝ) * ∑ i, |x i| := by
  rw [sine_averaged_range_symm x hz]
  congr 1
  simp_rw [Finset.sum_fiberwise_eq_sum_filter]
  simpa only [sinePicked, sum_singleton] using sine_split_pair_weighted (fun S => |∑ i ∈ S, x i|) hA

#print axioms sine_cyclic_setoid_unit
#print axioms sine_split_pair_weighted
#print axioms sine_averaged_range_pair
end Work2.Arithmetic
