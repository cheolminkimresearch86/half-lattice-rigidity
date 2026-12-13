module

public import Work2.PrimeModeGroups
public import Work2.W9PrimeBalancedPair

@[expose] public section

/-! True product coefficients for balanced common-prime exponent tuples. -/
noncomputable section
open Finset ArithmeticFunction Classical
namespace Work2.Arithmetic

theorem balanced_total {r S : ℕ} (c : BalancedChoice r S) : (∑ i,(c.1 i).2) = 2*S := by
  have H := congrArg₂ (·+·) (c.2.2 true) (c.2.2 false)
  change (∑ i,if (c.1 i).1=true then (c.1 i).2 else 0) + (∑ i,if (c.1 i).1=false then (c.1 i).2 else 0)=S+S at H
  rw [←Finset.sum_add_distrib] at H
  have he (i : Fin r) : (if (c.1 i).1=true then (c.1 i).2 else 0)+(if (c.1 i).1=false then (c.1 i).2 else 0) = (c.1 i).2 := by
    cases h : (c.1 i).1 <;> simp [h]
  simpa only [he,two_mul] using H

def exponentRow (r S p : ℕ) (T : ℝ) (G : Fin r→ℝ→ℂ) : ℂ :=
  ∑ c : BalancedChoice r S, ∏ i, primeModeValue T (G i) (c.1 i).1 (p^(c.1 i).2)

theorem prime_power_mode_bound {T : ℝ} (hT : 1<T) {p e : ℕ} (hp : 2≤p) (he : 0<e)
    (G : ℝ→ℂ) (C : ℝ) (hG : ∀ x, ‖G x‖≤C) (sign : Bool) :
    ‖primeModeValue T G sign (p^e)‖ ≤ (C/Real.log T)*(Real.log p / Real.sqrt ((p:ℝ)^e)) := by
  have hl := Real.log_pos hT
  have hn := vonMangoldt_nonneg (n:=p^e)
  have hlog : vonMangoldt (p^e) ≤ Real.log p := by rw [vonMangoldt_apply_pow he.ne'];exact vonMangoldt_le_log
  have hC := (norm_nonneg (G 0)).trans (hG 0)
  rw [primeModeValue,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  let d := Real.sqrt ((p^e:ℕ):ℝ)
  let u := if sign then logFrequency (Real.log T) (p^e) else -logFrequency (Real.log T) (p^e)
  have ha := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlog (Real.sqrt_nonneg ((p^e:ℕ):ℝ))) hl.le
  have hpos : 0≤Real.log (p:ℝ)/d/Real.log T :=
    div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤p by omega))) (Real.sqrt_nonneg _)) hl.le
  exact (mul_le_mul ha (hG u) (norm_nonneg _) hpos).trans_eq (by push_cast;ring)

theorem balanced_product_bound {r S p : ℕ} {T : ℝ} (hT : 1<T) (hp : 2≤p)
    (G : Fin r→ℝ→ℂ) (C : Fin r→ℝ) (hG : ∀ i x, ‖G i x‖≤ C i) (c : BalancedChoice r S) :
    ‖∏ i, primeModeValue T (G i) (c.1 i).1 (p^(c.1 i).2)‖ ≤
      ((∏ i,C i)/(Real.log T)^r)*((Real.log p)^r/(p:ℝ)^S) := by
  rw [norm_prod]
  apply (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ =>
    prime_power_mode_bound hT hp (c.2.1 i) (G i) (C i) (hG i) (c.1 i).1)).trans_eq
  rw [prod_mul_distrib,prod_div_distrib,prod_div_distrib,prod_const,prod_const,card_univ,Fintype.card_fin]
  congr 2
  have h : (∏ i,Real.sqrt ((p:ℝ)^(c.1 i).2)) = Real.sqrt (∏ i,(p:ℝ)^(c.1 i).2) := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _))).mpr
    rw [←Finset.prod_pow]
    exact prod_congr rfl (fun i _ => (Real.sq_sqrt (show 0≤(p:ℝ)^(c.1 i).2 by positivity)).symm)
  rw [h,Finset.prod_pow_eq_pow_sum,balanced_total,show 2*S=S*2 by omega,pow_mul,
    Real.sqrt_sq (by positivity)]

theorem exponent_row_box_bound {r : ℕ} (hr : 0<r) {T : ℝ} (hT : 1<T)
    (G : Fin r→ℝ→ℂ) (C : Fin r→ℝ) (hG : ∀ i x, ‖G i x‖≤ C i) (N K : ℕ) :
    (∑ i ∈ range N, ∑ k ∈ range K, ‖exponentRow r (k+2) (i+2) T G‖) ≤
      ((∏ i,C i)/(Real.log T)^r)*(primeGroupConstant r*(2*(2*(r:ℝ))^r)) := by
  let A := (∏ i,C i)/(Real.log T)^r
  have hA : 0≤A := div_nonneg (prod_nonneg (fun i _ => (norm_nonneg _).trans (hG i 0))) (pow_nonneg (Real.log_pos hT).le r)
  have H (i k : ℕ) : ‖exponentRow r (k+2) (i+2) T G‖ ≤ A*((Fintype.card (BalancedChoice r (k+2)):ℝ)*
      (Real.log (i+2:ℕ))^r/((i+2:ℕ):ℝ)^(k+2)) := by
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (s:=univ) (fun c _ => balanced_product_bound hT (show 2 ≤ i+2 by omega) G C hG c)).trans_eq
    rw [sum_const,card_univ,nsmul_eq_mul];dsimp only [A];ring
  have h := sum_le_sum (s:=range N) (fun i _ => sum_le_sum (s:=range K) (fun k _ => H i k))
  simp_rw [←Finset.mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left (all_group_weights r N K hr) hA)

#print axioms balanced_product_bound
#print axioms exponent_row_box_bound
end Work2.Arithmetic
