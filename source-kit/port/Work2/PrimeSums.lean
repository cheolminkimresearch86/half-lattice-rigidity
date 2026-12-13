module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic

@[expose] public section

/-! Elementary prime-power estimates for Appendix B.1, using the divisor identity
for von Mangoldt's function already proved in the pinned Mathlib. -/
noncomputable section
open Finset ArithmeticFunction
open scoped BigOperators Nat
namespace Work2.Arithmetic

private theorem factorial_log (n : ℕ) :
    Real.log (n.factorial:ℝ) = ∑ j ∈ Ioc 0 n, Real.log (j:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by ext j; simp only [mem_Ioc,mem_insert]; omega
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih,
      hi,Finset.sum_insert (by simp)]

theorem mangoldt_floor_factorial (n : ℕ) :
    Real.log (n.factorial:ℝ) = ∑ m ∈ Ioc 0 n, (vonMangoldt m : ℝ) * ((n/m:ℕ):ℝ) := by
  classical
  rw [factorial_log]
  have hrow (j : ℕ) (hj : j ∈ Ioc 0 n) :
      Real.log (j:ℝ) = ∑ m ∈ Ioc 0 n, if m ∣ j then vonMangoldt m else 0 := by
    rw [← Finset.sum_filter, ← vonMangoldt_sum]
    congr 1
    ext m
    obtain ⟨hp,hl⟩ := Finset.mem_Ioc.mp hj
    simp only [Nat.mem_divisors,Finset.mem_filter,Finset.mem_Ioc,ne_of_gt hp,and_true]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,(Nat.le_of_dvd hp h.1).trans hl⟩,h.1⟩,fun h => ⟨h.2,hp.ne'⟩⟩
  calc
    _ = ∑ j ∈ Ioc 0 n, ∑ m ∈ Ioc 0 n, if m ∣ j then vonMangoldt m else 0 :=
      Finset.sum_congr rfl hrow
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

end Work2.Arithmetic
