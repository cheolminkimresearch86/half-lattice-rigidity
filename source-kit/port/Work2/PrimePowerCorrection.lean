module

public import Work2.WeightedMangoldt
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! Effective higher-prime-power correction for the diagonal pair coefficient. -/
noncomputable section
open Finset ArithmeticFunction MeasureTheory Set
namespace Work2.Arithmetic

def mangoldtSquareSum (n : ℕ) : ℝ := ∑ m ∈ Finset.Ioc 0 n, (vonMangoldt m)^2/m

theorem integer_log_power_bound (n r : ℕ) (hr : 0<r) :
    (∑ i ∈ range n, (Real.log (i+2:ℕ))^r/(i+2:ℕ)^2) ≤ 2*(2*(r:ℝ))^r := by
  let f := fun x : ℝ => x^(-(3/2):ℝ)
  have hp : 0<(r:ℝ) := by exact_mod_cast hr
  have hmono : AntitoneOn f (Set.Icc (1:ℝ) (1+n)) := fun x hx y _ hxy =>
    Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx.1) hxy (by norm_num)
  have hsum := hmono.sum_le_integral (a:=n)
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ)< -1) (by norm_num : (0:ℝ)<1)
  have hhalf := integral_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ)< -1) (by norm_num : (0:ℝ)<1)
  norm_num at hhalf
  have htail : (∑ i ∈ range n, f ((i:ℝ)+2)) ≤ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α:=ℝ) n])] at hsum
    have hle : (∫x in Set.Ioc (1:ℝ) (1+n), f x) ≤ ∫x in Set.Ioi (1:ℝ), f x :=
      setIntegral_mono_set hi (ae_restrict_iff' measurableSet_Ioi |>.2 (ae_of_all _ (fun x hx => Real.rpow_nonneg ((zero_lt_one.trans (show 1<x from hx)).le) _)))
        (ae_of_all _ (fun _ hx => hx.1))
    simp only [Nat.cast_add,Nat.cast_one] at hsum
    convert hsum.trans (hle.trans_eq hhalf) using 2 <;> ring_nf
  let C := (2*(r:ℝ))^r
  have hterm (i : ℕ) : Real.log (i+2:ℕ)^r / ((i+2:ℕ):ℝ)^2 ≤ C*f ((i:ℝ)+2) := by
    let x : ℝ := i+2
    have hx : 0<x := by dsimp [x];positivity
    have h1 : 1≤x := by dsimp [x];linarith [Nat.cast_nonneg (α:=ℝ) i]
    let e : ℝ := 1/(2*r)
    have he : 0<e := by dsimp [e];positivity
    have H := pow_le_pow_left₀ (Real.log_nonneg h1) (Real.log_le_rpow_div hx.le he) r
    have he' : e*(r:ℝ) = 1/2 := by dsimp [e];field_simp <;> ring
    have hv : (x^e/e)^r = x^(1/2:ℝ)*C := by
      rw [div_eq_mul_inv,mul_pow,←Real.rpow_natCast (x^e),←Real.rpow_mul hx.le,he']
      simp [e,C]
    rw [hv] at H
    push_cast
    change (Real.log x)^r/x^2 ≤ C*x^(-(3/2):ℝ)
    apply (div_le_div_of_nonneg_right H (sq_nonneg x)).trans_eq
    rw [div_eq_mul_inv,←Real.rpow_natCast x,←Real.rpow_neg hx.le]
    calc
      _ = C*(x^(1/2:ℝ)*x^(-(2:ℝ))) := by push_cast;ring
      _ = _ := by rw [←Real.rpow_add hx];norm_num
  calc
    _ ≤ ∑ i ∈ range n, C*f ((i:ℝ)+2) := sum_le_sum (fun i _ => hterm i)
    _ = C*∑ i ∈ range n, f ((i:ℝ)+2) := (mul_sum ..).symm
    _ ≤ _ := by simpa [C,mul_comm] using mul_le_mul_of_nonneg_left htail (show 0≤C by dsimp [C];positivity)

private def correction (m : ℕ) : ℝ := (vonMangoldt m/m)*Real.log m-(vonMangoldt m)^2/m
private def powerTerm (p k : ℕ) : ℝ := ((k:ℝ)+1)*(Real.log p)^2/(p:ℝ)^(k+2)

private theorem term_nonneg (p k : ℕ) : 0≤powerTerm p k := by unfold powerTerm;positivity

private theorem term_power (p k : ℕ) (hp : Nat.Prime p) :
    correction (p^(k+2)) = powerTerm p k := by
  rw [correction,vonMangoldt_apply_pow (by omega),vonMangoldt_apply_prime hp,Nat.cast_pow,Real.log_pow]
  unfold powerTerm
  push_cast
  ring

private theorem term_geometric {p : ℕ} (hp : 2≤p) (N : ℕ) :
    (∑ k ∈ range N, powerTerm p k) ≤ 4*((Real.log p)^2/(p:ℝ)^2) := by
  let r : ℝ := 1/2
  have hG := hasSum_geometric_of_lt_one (by norm_num : 0≤r) (by norm_num : r<1)
  have hK := hasSum_coe_mul_geometric_of_norm_lt_one (r:=r) (by norm_num [r])
  have hT : HasSum (fun k:ℕ => ((k:ℝ)+1)*r^k) 4 := by
    convert hK.add hG using 1
    · funext k;simp only [Pi.add_apply,add_mul,one_mul]
    · norm_num [r]
  have hp' : 2≤(p:ℝ) := by exact_mod_cast hp
  have hi : (p:ℝ)⁻¹≤r := by dsimp [r];rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) hp'
  let C := (Real.log p)^2/(p:ℝ)^2
  have hC : 0≤C := by dsimp [C];positivity
  have ht (k : ℕ) : powerTerm p k ≤ C*(((k:ℝ)+1)*r^k) := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (by positivity : 0≤(p:ℝ))) hi k)
      (mul_nonneg hC (by positivity : 0≤(k:ℝ)+1))
    convert h using 1
    · unfold powerTerm C;rw [pow_add,inv_pow];ring
    · ring
  calc
    _ ≤ ∑ k ∈ range N, C*(((k:ℝ)+1)*r^k) := sum_le_sum (fun k _ => ht k)
    _ ≤ C*4 := ((hT.mul_left C).summable.sum_le_tsum _ (fun i _ => by dsimp [r];positivity)).trans_eq (hT.mul_left C).tsum_eq
    _ = _ := by ring



theorem weighted_minus_square_bound (n : ℕ) :
    0 ≤ weightedMangoldt n - mangoldtSquareSum n ∧ weightedMangoldt n - mangoldtSquareSum n ≤ 128 := by
  classical
  have E : weightedMangoldt n-mangoldtSquareSum n = ∑ m ∈ Finset.Ioc 0 n, correction m := by
    rw [weightedMangoldt,mangoldtSquareSum,←sum_sub_distrib];rfl
  rw [E]
  have hc (m : ℕ) : 0≤correction m := by
    have h := mul_nonneg (div_nonneg (vonMangoldt_nonneg (n:=m)) m.cast_nonneg) (sub_nonneg.mpr (vonMangoldt_le_log (n:=m)))
    convert h using 1 <;> unfold correction <;> ring
  let Z (i k m : ℕ) : ℝ := if (i+2)^(k+2)=m then powerTerm (i+2) k else 0
  have hZ (i k m) : 0≤Z i k m := by dsimp [Z];split <;> first | exact term_nonneg _ _ | rfl
  have H (m : ℕ) (hm : m ∈ Finset.Ioc 0 n) : correction m ≤ ∑ i ∈ range n,∑ k ∈ range n,Z i k m := by
    have hpos := sum_nonneg (s:=range n) (fun i _ => sum_nonneg (s:=range n) (fun k _ => hZ i k m))
    by_cases h : IsPrimePow m
    · obtain ⟨p,hp',j,hj',hp,hj,hm'⟩ := (isPrimePow_nat_iff_bounded m).mp h
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero =>
          change p^1=m at hm'
          rw [pow_one] at hm'
          rw [←hm',correction,vonMangoldt_apply_prime hp,show Real.log p/p*Real.log p-(Real.log p)^2/p=0 by ring]
          simpa only [hm'] using hpos
        | succ k =>
          let i := p-2
          have hi : i+2=p := Nat.sub_add_cancel hp.two_le
          have hin : i∈range n := mem_range.mpr (by dsimp [i];have := (Finset.mem_Ioc.mp hm).2;omega)
          have hkn : k∈range n := mem_range.mpr (by have := (Finset.mem_Ioc.mp hm).2;omega)
          have hm'' : p^(k+2)=m := hm'
          calc
            _ = Z i k m := by rw [←hm'',term_power p k hp];simp [Z,hi]
            _ ≤ ∑ j ∈ range n,Z i j m := single_le_sum (fun j _ => hZ i j m) hkn
            _ ≤ ∑ i ∈ range n,∑ j ∈ range n,Z i j m :=
              single_le_sum (fun l _ => sum_nonneg (fun j _ => hZ l j m)) hin
    · simpa [correction,vonMangoldt_eq_zero_iff.mpr h] using hpos
  refine ⟨sum_nonneg (fun m _ => hc m),?_⟩
  calc
    _ ≤ ∑ m ∈ Finset.Ioc 0 n,∑ i ∈ range n,∑ k ∈ range n,Z i k m := sum_le_sum H
    _ = ∑ i ∈ range n,∑ k ∈ range n,∑ m ∈ Finset.Ioc 0 n,Z i k m := by
      rw [sum_comm];apply sum_congr rfl;intro i _;rw [sum_comm]
    _ ≤ ∑ i ∈ range n,∑ k ∈ range n,powerTerm (i+2) k := by
      apply sum_le_sum;intro i _
      apply sum_le_sum;intro k _
      simp only [Z,Finset.sum_ite_eq,Finset.sum_const_zero]
      split <;> first | rfl | exact term_nonneg _ _
    _ ≤ ∑ i ∈ range n,4*(Real.log (i+2:ℕ)^2/((i+2:ℕ):ℝ)^2) :=
      sum_le_sum (fun i _ => term_geometric (show 2 ≤ i + 2 by omega) n)
    _ ≤ 128 := by
      rw [←mul_sum]
      have h := integer_log_power_bound n 2 (by decide)
      norm_num at h
      push_cast
      linarith

theorem mangoldt_square_explicit {n : ℕ} (hn : 0<n) :
    |mangoldtSquareSum n-(Real.log n)^2/2| ≤ 9*Real.log n+128 := by
  have h := weighted_mangoldt_explicit hn
  obtain ⟨hP,hQ⟩ := weighted_minus_square_bound n
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩

#print axioms integer_log_power_bound
#print axioms weighted_minus_square_bound
#print axioms mangoldt_square_explicit
end Work2.Arithmetic
