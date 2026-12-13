module

public import Work2.PrimeSums
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! An explicit linear bound for the sum of Λ using the central binomial
coefficient and the factorial logarithm. -/
noncomputable section
open Finset ArithmeticFunction
namespace Work2.Arithmetic
def psi (N : ℕ) : ℝ := ∑ m ∈ Ioc 0 N, vonMangoldt m

theorem psi_mono : Monotone psi := fun n m h => Finset.sum_le_sum_of_subset_of_nonneg
  (Finset.Ioc_subset_Ioc le_rfl h) (fun _ _ _ => vonMangoldt_nonneg)

theorem dyadic_psi (n : ℕ) : psi (2*n) - psi n ≤ (2*n:ℝ)*Real.log 2 := by
  have hsplit : Ioc 0 (2*n) = Ioc 0 n ∪ Ioc n (2*n) := by
    ext m; simp only [mem_Ioc,mem_union]; omega
  have hdis : Disjoint (Ioc 0 n) (Ioc n (2*n)) := by
    apply Finset.disjoint_left.mpr; intro m hm hn; exact (not_le_of_gt (Finset.mem_Ioc.mp hn).1) (Finset.mem_Ioc.mp hm).2
  have hb (m : ℕ) (hm : m ∈ Ioc n (2*n)) : 1 ≤ (2*n)/m := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hm
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hu)
  have hd (m : ℕ) : 2*(n/m) ≤ (2*n)/m := Nat.mul_div_le_mul_div_assoc _ _ _
  have hlog1 := mangoldt_floor_factorial (2*n)
  rw [hsplit,Finset.sum_union hdis] at hlog1
  have hlog0 := mangoldt_floor_factorial n
  have htop : (∑ m ∈ Ioc 0 n, vonMangoldt m * ((2*(n/m):ℕ):ℝ)) ≤
      ∑ m ∈ Ioc 0 n, vonMangoldt m * (((2*n)/m:ℕ):ℝ) :=
    sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hd m) vonMangoldt_nonneg)
  have htail : (∑ m ∈ Ioc n (2*n), vonMangoldt m) ≤
      ∑ m ∈ Ioc n (2*n), vonMangoldt m * (((2*n)/m:ℕ):ℝ) := by
    apply sum_le_sum
    intro m hm
    exact le_mul_of_one_le_right vonMangoldt_nonneg (by exact_mod_cast hb m hm)
  have htop' : 2*Real.log (n.factorial:ℝ) ≤ ∑ m ∈ Ioc 0 n, vonMangoldt m * (((2*n)/m:ℕ):ℝ) := by
    rw [hlog0, Finset.mul_sum]
    convert htop using 1
    apply sum_congr rfl; intro m _; push_cast; ring
  have hfact := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n=n by omega] at hfact
  have he : Real.log ((2*n).factorial:ℝ) =
      Real.log ((2*n).choose n:ℝ) + 2*Real.log (n.factorial:ℝ) := by
    rw [← hfact]
    push_cast
    have hc : 0 < ((2*n).choose n:ℝ) := by exact_mod_cast Nat.choose_pos (show n ≤ 2*n by omega)
    have hf : (n.factorial:ℝ) ≠ 0 := by positivity
    rw [Real.log_mul (mul_ne_zero hc.ne' hf) hf,Real.log_mul hc.ne' hf]; ring
  have hbin : Real.log ((2*n).choose n:ℝ) ≤ (2*n:ℝ)*Real.log 2 := by
    by_cases hn : n=0
    · simp [hn]
    have h := Nat.choose_le_two_pow (2*n) n
    have hc : 0 < ((2*n).choose n:ℝ) := by exact_mod_cast Nat.choose_pos (show n ≤ 2*n by omega)
    have hh := Real.log_le_log hc (show ((2*n).choose n:ℝ) ≤ (2:ℝ)^(2*n) by exact_mod_cast h)
    simpa [Real.log_pow] using hh
  unfold psi
  rw [hsplit,Finset.sum_union hdis]; linarith

theorem psi_le_linear (n : ℕ) : psi n ≤ 4*Real.log 2*n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : n < 3
    · have h1 : Ioc 0 1 = ({1}:Finset ℕ) := by decide
      have h2 : Ioc 0 2 = ({1,2}:Finset ℕ) := by decide
      interval_cases n <;> simp [psi,h1,h2,ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two] <;>
        linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
    let k := (n+1)/2
    have hk : k < n := by dsimp [k]; omega
    have hn : n ≤ 2*k := by dsimp [k]; omega
    have hb : 6*k ≤ 4*n := by dsimp [k]; omega
    have hi := ih k hk
    have hm := psi_mono hn
    have hd := dyadic_psi k
    have hmul := mul_le_mul_of_nonneg_right (show (6:ℝ)*k ≤ 4*n by exact_mod_cast hb)
      (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
    linarith

end Work2.Arithmetic
