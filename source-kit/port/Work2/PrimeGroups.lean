module

public import Work2.PrimePowerCorrection
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! The combinatorial and analytic estimates for a common-prime group on the diagonal. -/
noncomputable section
open Finset
namespace Work2.Arithmetic

/-- Equality of the two integer products forces separate balance at every prime. -/
theorem signed_exponent_balance {ι : Type*} (plus minus : Finset ι) (p e : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hprod : (∏ i ∈ plus, p i ^ e i) = ∏ i ∈ minus, p i ^ e i) (q : ℕ) :
    (∑ i ∈ plus, if p i=q then e i else 0) = ∑ i ∈ minus, if p i=q then e i else 0 := by
  classical
  have H (s : Finset ι) : (∏ i ∈ s,p i ^ e i).factorization q =
      ∑ i ∈ s,if p i=q then e i else 0 := by
    rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (hp i).ne_zero)]
    change (Finsupp.applyAddHom q) (∑ x ∈ s,(p x ^ e x).factorization) = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [(hp i).factorization_pow]
    by_cases h : p i=q
    · simp [h]
    · simp [Finsupp.single_eq_of_ne h,h]
  rw [←H plus,←H minus,hprod]

/-- With positive exponents, a balanced group of at least three labels has total exponent at least two on each side. -/
theorem balanced_group_size {ι : Type*} [DecidableEq ι] (plus minus : Finset ι) (e : ι → ℕ)
    (he : ∀ i, 0<e i) (h : ∑ i ∈ plus,e i = ∑ i ∈ minus,e i)
    (hr : 3≤plus.card+minus.card) : 2≤∑ i ∈ plus,e i := by
  have hcard (s : Finset ι) : s.card ≤ ∑ i ∈ s,e i := by
    simpa only [Finset.sum_const,smul_eq_mul,mul_one] using sum_le_sum (s:=s) (f:=fun _ => (1:ℕ)) (g:=e) (fun i _ => he i)
  have := hcard plus
  have := hcard minus
  omega

/-- A positive nonempty two-label group contains one label per side, with equal exponents. -/
theorem balanced_group_pair {ι : Type*} [DecidableEq ι] (plus minus : Finset ι) (e : ι → ℕ)
    (he : ∀ i, 0<e i) (h : ∑ i ∈ plus,e i = ∑ i ∈ minus,e i)
    (hr : plus.card+minus.card=2) :
    ∃ i j, plus={i} ∧ minus={j} ∧ e i=e j := by
  have hn (s : Finset ι) : ∑ i ∈ s,e i=0 → s=∅ := by
    intro h'
    by_contra hh
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hh
    have := single_le_sum (f:=e) (fun k _ => Nat.zero_le _) hi
    have := he i
    omega
  have h₁ : plus≠∅ := by intro H;rw [H,sum_empty] at h;have H' := hn minus h.symm;simp [H,H'] at hr
  have h₂ : minus≠∅ := by intro H;rw [H,sum_empty] at h;exact h₁ (hn plus h)
  have cp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h₁)
  have cm := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h₂)
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show plus.card=1 by omega)
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show minus.card=1 by omega)
  exact ⟨i,j,hi,hj,by simpa only [hi,hj,sum_singleton] using h⟩

/-- Effectively bounds the sign/exponent multiplicity by summing the geometric tail. -/
def primeGroupConstant (r : ℕ) : ℝ := 8^r*r.factorial*2^(r+1)

theorem prime_group_row (r N p : ℕ) (hp : 2≤p) :
    (∑ k ∈ range N,(2:ℝ)^r*(2*((k:ℝ)+2))^r/((p:ℝ)^(k+2))) ≤ primeGroupConstant r/(p:ℝ)^2 := by
  let z : ℝ := 1/2
  let C : ℝ := 8^r*r.factorial/((p:ℝ)^2)
  have hC : 0≤C := by dsimp [C];positivity
  have hp' : (2:ℝ)≤p := by exact_mod_cast hp
  have hI : (p:ℝ)⁻¹≤z := by rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) hp'
  have hG := hasSum_choose_mul_geometric_of_norm_lt_one r (r:=z) (by norm_num [z])
  have hterm (k : ℕ) : (2:ℝ)^r*(2*((k:ℝ)+2))^r/(p:ℝ)^(k+2) ≤ C*(((k+r).choose r : ℝ)*z^k) := by
    have hc := Nat.pow_succ_le_ascFactorial (k+1) r
    rw [Nat.ascFactorial_eq_factorial_mul_choose] at hc
    have hc' : ((k:ℝ)+1)^r ≤ r.factorial*((k+r).choose r:ℝ) := by exact_mod_cast hc
    have hnum : (2:ℝ)^r*(2*((k:ℝ)+2))^r ≤ 8^r*(r.factorial*((k+r).choose r:ℝ)) := by
      rw [←mul_pow]
      calc
        _ ≤ (8*((k:ℝ)+1))^r := pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) _
        _ = 8^r*((k:ℝ)+1)^r := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hc' (by positivity)
    have hg := pow_le_pow_left₀ (inv_nonneg.mpr p.cast_nonneg) hI k
    have h := mul_le_mul hnum hg (pow_nonneg (inv_nonneg.mpr p.cast_nonneg) _) (by positivity)
    have h' := div_le_div_of_nonneg_right h (sq_nonneg (p:ℝ))
    convert h' using 1
    · rw [pow_add,inv_pow];ring
    · dsimp only [C];ring
  calc
    _ ≤ ∑ k ∈ range N,C*(((k+r).choose r:ℝ)*z^k) := sum_le_sum (fun k _ => hterm k)
    _ ≤ C*(1/(1-z)^(r+1)) := ((hG.mul_left C).summable.sum_le_tsum _ (fun k _ => by dsimp [z];positivity)).trans_eq (hG.mul_left C).tsum_eq
    _ = _ := by
      have he : (1/(1-z)^(r+1):ℝ) = 2^(r+1) := by rw [one_div,←inv_pow];norm_num [z]
      rw [he];unfold primeGroupConstant C;ring

/-- Explicit combined bound for all prime indices and all total exponents in arbitrary finite boxes. -/
theorem repeated_prime_group_bound (r N K : ℕ) (hr : 0<r) :
    (∑ i ∈ range N, ∑ k ∈ range K,
      (Real.log (i+2:ℕ))^r*((2:ℝ)^r*(2*((k:ℝ)+2))^r/((i+2:ℕ):ℝ)^(k+2))) ≤
      primeGroupConstant r*(2*(2*(r:ℝ))^r) := by
  have h (i : ℕ) : (∑ k ∈ range K,(Real.log (i+2:ℕ))^r*((2:ℝ)^r*(2*((k:ℝ)+2))^r/((i+2:ℕ):ℝ)^(k+2))) ≤
      primeGroupConstant r*((Real.log (i+2:ℕ))^r/((i+2:ℕ):ℝ)^2) := by
    rw [←mul_sum]
    have hh := prime_group_row r K (i+2) (by omega)
    have hl : 0≤Real.log (i+2:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ i+2 by omega))
    exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hl r)).trans_eq (by ring)
  have hC : 0≤primeGroupConstant r := by unfold primeGroupConstant;positivity
  exact (sum_le_sum (s:=range N) (fun i _ => h i)).trans ((mul_sum ..).symm.le.trans
    (mul_le_mul_of_nonneg_left (integer_log_power_bound N r hr) hC))

#print axioms signed_exponent_balance
#print axioms balanced_group_pair
#print axioms repeated_prime_group_bound
end Work2.Arithmetic
