module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic

@[expose] public section

/-! Complement symmetrization of the signed range contribution. -/
noncomputable section
open Finset
namespace Work2.Arithmetic

private theorem sine_split_pair_weight (z : ℝ) (a b n : ℕ) (hab : a+b=n)
    (ha : a=0 → z=0) (hb : b=0 → z=0) :
    z * (a-1).factorial * b.factorial * (-1:ℝ)^(n-1) / n +
      z * (b-1).factorial * a.factorial * (-1:ℝ)^(n-1) / n =
    -(z * ((-1:ℝ)^(a-1) * (a-1).factorial) * ((-1:ℝ)^(b-1) * (b-1).factorial)) := by
  cases a with
  | zero => simp [ha rfl]
  | succ a =>
    cases b with
    | zero => simp [hb rfl]
    | succ b =>
      have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      rw [show n-1=a+b+1 by omega, pow_succ, pow_add, Nat.succ_sub_one, Nat.succ_sub_one,
        Nat.factorial_succ, Nat.factorial_succ]
      field_simp
      rw [← hab]
      push_cast
      ring

/-- Complementary selections have opposite total frequency. This allows the
factorial for all unused blocks to be replaced by their cyclic factorial and
a universal factor of negative one half. The empty and full selections each
have zero weight, including when the underlying type is empty. -/
theorem sine_complement_symm {A : Type*} [Fintype A] [DecidableEq A]
    (x : A → ℝ) (hz : ∑ i, x i = 0) :
    (∑ U : Finset A, |∑ i ∈ U, x i| * (U.card - 1).factorial * Uᶜ.card.factorial *
      (-1:ℝ)^(Fintype.card A - 1) / Fintype.card A) =
    -(1/2:ℝ) * (∑ U : Finset A, |∑ i ∈ U, x i| * ((-1:ℝ)^(U.card-1) * (U.card-1).factorial) *
      ((-1:ℝ)^(Uᶜ.card-1) * (Uᶜ.card-1).factorial)) := by
  let f : Finset A → ℝ := fun U => |∑ i ∈ U, x i| * (U.card - 1).factorial * Uᶜ.card.factorial *
    (-1:ℝ)^(Fintype.card A - 1) / Fintype.card A
  let g : Finset A → ℝ := fun U => |∑ i ∈ U, x i| * ((-1:ℝ)^(U.card-1) * (U.card-1).factorial) *
    ((-1:ℝ)^(Uᶜ.card-1) * (Uᶜ.card-1).factorial)
  have pair (U : Finset A) : f U + f Uᶜ = -g U := by
    have he : (∑ i ∈ Uᶜ, x i) = -(∑ i ∈ U, x i) := by
      have h := Finset.sum_add_sum_compl U x
      rw [hz] at h
      linarith
    dsimp only [f, g]
    rw [compl_compl, he, abs_neg]
    apply sine_split_pair_weight _ _ _ _ (card_add_card_compl U)
    · intro h
      simp [card_eq_zero.mp h]
    · intro h
      rw [← abs_neg, ← he, card_eq_zero.mp h]
      simp
  let e : Finset A ≃ Finset A :=
    ⟨fun U => Uᶜ, fun U => Uᶜ, fun U => compl_compl U, fun U => compl_compl U⟩
  have h : (∑ U, f U) + (∑ U, f U) = -(∑ U, g U) := by
    calc
      _ = (∑ U, f U) + (∑ U, f Uᶜ) := congrArg ((∑ U, f U) + ·) (e.sum_comp f).symm
      _ = _ := by rw [← sum_add_distrib]; simp_rw [pair]; rw [sum_neg_distrib]
  change (∑ U, f U) = -(1/2:ℝ) * ∑ U, g U
  linarith

#print axioms sine_complement_symm
end Work2.Arithmetic
