module

public import Work2.MangoldtMertens
public import Mathlib.Order.Interval.Finset.SuccPred

@[expose] public section

/-! Explicit log-weighted partial summation for the diagonal calculation. -/
noncomputable section
namespace Work2.Arithmetic
open Finset ArithmeticFunction

def weightedMangoldt (n : ℕ) : ℝ := ∑ m ∈ Ioc 0 n, (vonMangoldt m / m)*Real.log m

private theorem partial_succ (f : ℕ → ℝ) (n : ℕ) :
    (∑ m ∈ Ioc 0 (n+1), f m)=f (n+1)+∑ m ∈ Ioc 0 n, f m := by
  have he : Ioc 0 (n+1)=insert (n+1) (Ioc 0 n) := by
    ext m; simp only [mem_Ioc,mem_insert];omega
  rw [he,sum_insert (by simp)]

private def error (n : ℕ) := weightedMangoldt n-mangoldtSum n*Real.log n+(Real.log n)^2/2

private theorem increment {n : ℕ} (hn : 0<n) :
    |error (n+1)-error n|≤5*(Real.log (n+1:ℕ)-Real.log n) := by
  let y := Real.log (n+1:ℕ)-Real.log n
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  have h1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hy : 0≤y := sub_nonneg.mpr (Real.log_le_log hp (by push_cast;linarith))
  have hy1 : y≤1 := by
    have hh := Real.log_le_sub_one_of_pos (x:=((n:ℝ)+1)/n) (by positivity)
    rw [Real.log_div (by positivity) hp.ne'] at hh
    have hu : ((n:ℝ)+1)/n ≤ 2 := (div_le_iff₀ hp).2 (by linarith)
    dsimp [y];push_cast;linarith
  obtain ⟨hl,hu⟩ := mangoldt_first_explicit hn
  have H : |Real.log n-mangoldtSum n|≤4 := abs_le.mpr
    ⟨by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)],by linarith⟩
  have he : error (n+1)-error n = (Real.log n-mangoldtSum n)*y+y^2/2 := by
    have ha : mangoldtSum (n+1) = _ := partial_succ (fun m => vonMangoldt m / (m:ℝ)) n
    have hb : weightedMangoldt (n+1) = _ := partial_succ (fun m => vonMangoldt m / (m:ℝ)*Real.log m) n
    unfold error;rw [ha,hb];change _ = (Real.log n-(∑ m ∈ Ioc 0 n, vonMangoldt m/m))*y+y^2/2
    dsimp [y,weightedMangoldt,mangoldtSum];ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hy,abs_of_nonneg (by positivity : 0≤y^2/2)]
  change _ ≤ 5*y
  have h₂ : y^2≤y := by have := mul_le_mul_of_nonneg_left hy1 hy;simpa [sq] using this
  calc
    _ ≤ 4*y+y/2 := add_le_add (mul_le_mul_of_nonneg_right H hy) (div_le_div_of_nonneg_right h₂ (by norm_num))
    _ ≤ 4*y+y := by linarith [half_le_self hy]
    _ = 5*y := by ring

private theorem error_bound (n : ℕ) : |error (n+1)|≤5*Real.log (n+1:ℕ) := by
  induction n with
  | zero =>
    have hh : Ioc 0 1 = ({1}:Finset ℕ) := by decide
    norm_num [error,weightedMangoldt,mangoldtSum,hh]
  | succ n ih =>
    have h := increment (n:=n+1) (by omega)
    calc
      _ = |(error (n+1+1)-error (n+1))+error (n+1)| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith

theorem weighted_mangoldt_explicit {n : ℕ} (hn : 0<n) :
    |weightedMangoldt n-(Real.log n)^2/2| ≤ 9*Real.log n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let n := k+1
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hl := Real.log_nonneg hn1
  obtain ⟨ha,hb⟩ := mangoldt_first_explicit hn
  have HA : |mangoldtSum n-Real.log n|≤4 := abs_le.mpr
    ⟨by change _ ≤ mangoldtSum (k+1)-Real.log (k+1:ℕ);linarith,
     by change mangoldtSum (k+1)-Real.log (k+1:ℕ)≤_;linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩
  calc
    _ = |error n + (mangoldtSum n-Real.log n)*Real.log n| := by dsimp [n,error];ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg hl]
      have he : |error n|≤5*Real.log n := error_bound k
      change _ ≤ 9*Real.log n
      linarith [mul_le_mul_of_nonneg_right HA hl]

end Work2.Arithmetic
