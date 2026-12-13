module

public import Work2.W13SineSplit
public import Work2.W13SineSplitSymm
public import Work2.W13SinePartitions

@[expose] public section

/-!
Two-sided cyclic cancellation for the range term of the sine cumulant.
The factorization applies to every function of the selected labels.
-/
noncomputable section
open Finset Classical
namespace Work2.Arithmetic

local instance instSetoidW13SineSplitCancel (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _
local instance instQuotientW13SineSplitCancel {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _

variable {A : Type*} [Fintype A]

/-- At order at least three, one of the two sides has at least two labels.
Its alternating cyclic partition sum vanishes independently of the other side. -/
theorem sine_split_cancel_weight (w : Finset A → ℝ) (hA : 3 ≤ Fintype.card A) :
    (∑ s : Setoid A, ∑ U : Finset (Quotient s),
      w (sinePicked s U) * ((-1:ℝ)^(U.card-1) * (U.card-1).factorial) *
        ((-1:ℝ)^(Uᶜ.card-1) * (Uᶜ.card-1).factorial)) = 0 := by
  let a : ℕ → ℝ := fun n => (-1:ℝ)^(n-1) * (n-1).factorial
  rw [sine_split_regroup w a a]
  apply sum_eq_zero
  intro S _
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

/-- The alternating two-sided sum of absolute partial frequencies vanishes
in every order at least three. No zero-total-frequency condition is needed
for this identity over all selections, including the empty and full ones. -/
theorem sine_split_cancel (x : A → ℝ) (hA : 3 ≤ Fintype.card A) :
    (∑ s : Setoid A, ∑ U : Finset (Quotient s),
      |∑ c ∈ U, ∑ i : A with Quotient.mk s i = c, x i| *
        ((-1:ℝ)^(U.card-1) * (U.card-1).factorial) *
        ((-1:ℝ)^(Uᶜ.card-1) * (Uᶜ.card-1).factorial)) = 0 := by
  simp_rw [Finset.sum_fiberwise_eq_sum_filter]
  exact sine_split_cancel_weight (fun S => |∑ i ∈ S, x i|) hA

/-- Apply complementary selection symmetry on each quotient of the label set. -/
theorem sine_averaged_range_symm (x : A → ℝ)
    (hz : ∑ i, x i = 0) :
    (∑ s : Setoid A, ∑ U : Finset (Quotient s),
      |∑ c ∈ U, ∑ i : A with Quotient.mk s i = c, x i| *
        (U.card-1).factorial * Uᶜ.card.factorial *
        (-1:ℝ)^(Fintype.card (Quotient s)-1) / Fintype.card (Quotient s)) =
      -(1/2:ℝ) * (∑ s : Setoid A, ∑ U : Finset (Quotient s),
          |∑ c ∈ U, ∑ i : A with Quotient.mk s i = c, x i| *
            ((-1:ℝ)^(U.card-1) * (U.card-1).factorial) *
            ((-1:ℝ)^(Uᶜ.card-1) * (Uᶜ.card-1).factorial)) := by
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro s _
  exact sine_complement_symm _ ((Finset.sum_fiberwise univ (Quotient.mk s) x).trans hz)

/-- The range term after averaging over all linear orders of the blocks.
The sign and divisor are applied before summing over setoids. -/
theorem sine_averaged_range_cancel (x : A → ℝ) (hA : 3 ≤ Fintype.card A)
    (hz : ∑ i, x i = 0) :
    (∑ s : Setoid A, ∑ U : Finset (Quotient s),
      |∑ c ∈ U, ∑ i : A with Quotient.mk s i = c, x i| *
        (U.card-1).factorial * Uᶜ.card.factorial *
        (-1:ℝ)^(Fintype.card (Quotient s)-1) / Fintype.card (Quotient s)) = 0 := by
  rw [sine_averaged_range_symm x hz, sine_split_cancel x hA, mul_zero]

#print axioms sine_averaged_range_symm

#print axioms sine_averaged_range_cancel
#print axioms sine_split_cancel_weight
#print axioms sine_split_cancel
end Work2.Arithmetic
