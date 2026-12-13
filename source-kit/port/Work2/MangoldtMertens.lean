module

public import Work2.ChebyshevBound
public import Mathlib.Data.Nat.Cast.Order.Field

@[expose] public section

/-! Effective first Mertens estimate using the Chebyshev bound already checked
in this project. All constants apply at every positive integer. -/
noncomputable section
open Finset ArithmeticFunction
namespace Work2.Arithmetic

def mangoldtSum (n : ℕ) : ℝ := ∑ m ∈ Ioc 0 n, vonMangoldt m / m

theorem logFactorial_bounds (n : ℕ) : (n:ℝ)*Real.log n - n ≤ Real.log (n.factorial : ℝ) ∧
    Real.log (n.factorial : ℝ) ≤ n*Real.log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul,Real.log_mul (by positivity) (by positivity), Nat.cast_succ]
    by_cases hn : n = 0
    · simp [hn]
    have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hx := Real.log_le_sub_one_of_pos (x:=((n:ℝ)+1)/n) (by positivity)
    rw [Real.log_div (by positivity) hp.ne'] at hx
    have he : (((n:ℝ)+1)/n - 1)*(n:ℝ) = 1 := by field_simp <;> ring
    have hh := mul_le_mul_of_nonneg_right hx hp.le
    rw [he] at hh
    have hu := mul_le_mul_of_nonneg_left (Real.log_le_log hp (show (n:ℝ) ≤ n+1 by linarith)) hp.le
    constructor <;> nlinarith [ih.1,ih.2]

theorem mangoldt_first_explicit {n : ℕ} (hn : 0 < n) :
    Real.log n - 1 ≤ mangoldtSum n ∧ mangoldtSum n ≤ Real.log n + 4*Real.log 2 := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsplit : (n:ℝ)*mangoldtSum n =
      ∑ m ∈ Ioc 0 n, vonMangoldt m * ((n:ℝ)/m) := by
    rw [mangoldtSum,Finset.mul_sum]
    apply sum_congr rfl
    intro m _; ring
  have hlo : Real.log (n.factorial:ℝ) ≤ (n:ℝ)*mangoldtSum n := by
    rw [hsplit,mangoldt_floor_factorial]
    exact sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left Nat.cast_div_le vonMangoldt_nonneg)
  have hhi : (n:ℝ)*mangoldtSum n ≤ Real.log (n.factorial:ℝ) + psi n := by
    rw [hsplit,mangoldt_floor_factorial,psi,← sum_add_distrib]
    apply sum_le_sum
    intro m hm
    have hp := (Finset.mem_Ioc.mp hm).1
    have hm' : (0:ℝ)<m := by exact_mod_cast hp
    have h := Nat.lt_mul_div_succ n hp
    have hrat : (n:ℝ)/m ≤ ((n/m:ℕ):ℝ)+1 := (div_le_iff₀ hm').mpr (by
      have : (n:ℝ) < (m:ℝ)*(((n/m:ℕ):ℝ)+1) := by exact_mod_cast h
      linarith)
    nlinarith [mul_le_mul_of_nonneg_left hrat (vonMangoldt_nonneg (n:=m))]
  obtain ⟨hlf,huf⟩ := logFactorial_bounds n
  constructor
  · apply le_of_mul_le_mul_left _ hpos
    nlinarith
  · apply le_of_mul_le_mul_left _ hpos
    nlinarith [psi_le_linear n]

end Work2.Arithmetic
