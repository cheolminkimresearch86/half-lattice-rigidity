module

public import Work2.PrimeGroups
public import Work2.W9PrimeModes

@[expose] public section

/-! Prime classes and the sign/exponent count for the actual finite mode expansion. -/
noncomputable section
open Finset ArithmeticFunction
namespace Work2.Arithmetic

/-- Positive exponents occur on both sides of the balanced product. -/
def BalancedChoice (r S : ℕ) := {c : Fin r → Bool × ℕ //
    (∀ i, 0<(c i).2) ∧ (∀ b : Bool, (∑ i, if (c i).1=b then (c i).2 else 0) = S)}

theorem BalancedChoice.le {r S : ℕ} (c : BalancedChoice r S) (i : Fin r) : (c.1 i).2 ≤ S := by
  apply le_trans _ (c.2.2 (c.1 i).1).le
  have h := single_le_sum (s:=univ) (f:=fun j : Fin r => if (c.1 j).1=(c.1 i).1 then (c.1 j).2 else 0)
    (fun j _ => Nat.zero_le _) (mem_univ i)
  simpa using h

def choiceEncoding {r S : ℕ} (c : BalancedChoice r S) : Fin r → Bool × Fin S :=
  fun i => ⟨(c.1 i).1,⟨(c.1 i).2-1,by have := c.le i;have := c.2.1 i;omega⟩⟩

theorem choiceEncoding_injective (r S : ℕ) : Function.Injective (@choiceEncoding r S) := by
  intro x y h
  apply Subtype.ext
  funext i
  have H := congrFun h i
  have H₁ := congrArg Prod.fst H
  have H₂ := congrArg (fun p : Bool×Fin S => p.2.val) H
  change (x.1 i).2-1=(y.1 i).2-1 at H₂
  change (x.1 i).1=(y.1 i).1 at H₁
  apply Prod.ext H₁
  have := x.2.1 i
  have := y.2.1 i
  omega

instance (r S : ℕ) : Fintype (BalancedChoice r S) :=
  Fintype.ofInjective _ (choiceEncoding_injective r S)

theorem balanced_choice_bound (r S : ℕ) :
    Fintype.card (BalancedChoice r S) ≤ 2^r*(2*S)^r := by
  have H := Fintype.card_le_of_injective (@choiceEncoding r S) (choiceEncoding_injective r S)
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at H
  exact H.trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0<2) r))

/-- Nonzero mode tuples have a genuine prime and a positive exponent for every label. -/
theorem mode_prime_power_data {r : ℕ} {T : ℝ} {b : Fin r→ℝ} {G : Fin r→ℝ→ℂ}
    (q : ∀ i,PrimeMode T (b i)) (h : (∏ i,modeCoefficient T (b i) (G i) (q i)) ≠ 0) :
    ∃ p e : Fin r→ℕ, (∀ i,(p i).Prime) ∧ (∀ i,0<e i) ∧ (∀ i,p i^e i=modeInteger (q i)) := by
  have H (i : Fin r) : vonMangoldt (modeInteger (q i)) ≠ 0 := by
    intro hi
    apply h
    apply prod_eq_zero (mem_univ i)
    simp [modeCoefficient,hi]
  choose p e hp he hpe using fun i => (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp (H i))
  exact ⟨p,e,hp,he,hpe⟩

theorem mode_prime_groups {r : ℕ} {T : ℝ} {b : Fin r→ℝ} {G : Fin r→ℝ→ℂ}
    (q : ∀ i,PrimeMode T (b i)) (hc : (∏ i,modeCoefficient T (b i) (G i) (q i)) ≠ 0)
    (hd : modeProduct q true=modeProduct q false) :
    ∃ p e : Fin r→ℕ, (∀ i,(p i).Prime) ∧ (∀ i,0<e i) ∧ (∀ i,p i^e i=modeInteger (q i)) ∧
      ∀ z, (∑ i ∈ univ.filter (fun i => (q i).1=true ∧ p i=z),e i)=
        ∑ i ∈ univ.filter (fun i => (q i).1=false ∧ p i=z),e i := by
  obtain ⟨p,e,hp,he,hpe⟩ := mode_prime_power_data q hc
  let side (d : Bool) := univ.filter fun i => (q i).1=d
  have hm (d) : ∏ i ∈ side d,p i^e i=modeProduct q d := by simp [side,hpe,modeProduct,prod_filter]
  refine ⟨p,e,hp,he,hpe,fun z => ?_⟩
  have H := signed_exponent_balance (side true) (side false) p e hp ((hm true).trans (hd.trans (hm false).symm)) z
  simpa only [side,←sum_filter,filter_filter] using H

theorem all_group_weights (r N K : ℕ) (hr : 0<r) :
    (∑ i ∈ range N, ∑ k ∈ range K, (Fintype.card (BalancedChoice r (k+2)):ℝ)*
      (Real.log (i+2:ℕ))^r/((i+2:ℕ):ℝ)^(k+2)) ≤ primeGroupConstant r*(2*(2*(r:ℝ))^r) := by
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => ?_))).trans (repeated_prime_group_bound r N K hr)
  have hc : (Fintype.card (BalancedChoice r (k+2)):ℝ) ≤ (2:ℝ)^r*(2*((k:ℝ)+2))^r := by
    exact_mod_cast balanced_choice_bound r (k+2)
  have hl : 0≤Real.log (i+2:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ i+2 by omega))
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (pow_nonneg hl _)) (by positivity)).trans_eq (by ring)

#print axioms mode_prime_groups
#print axioms all_group_weights
end Work2.Arithmetic
