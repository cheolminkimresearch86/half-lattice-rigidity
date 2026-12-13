module

public import W15DiagWick
public import W15DiagPair

@[expose] public section

/-! Uniform diagonal approximation. The product comparison uses the same
row and covariance budgets for every merged family and every subset. -/
noncomputable section
open Finset Classical
namespace Work2.Arithmetic

local instance {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _
local instance (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _

private theorem diag_product {A : Type*} [Fintype A] (hc : Fintype.card A ≤ 8)
    (f g : A→ℂ) {R P L : ℝ} (hr : 1≤R) (hp : 0≤P) (hl : 1≤L)
    (hf : ∀i,‖f i‖≤R) (he : ∀i,‖f i - g i‖≤P/L) :
    ‖(∏ i,f i) - ∏ i,g i‖ ≤ 8*(P/L)*(R+P)^8 := by
  have hL : 0<L := lt_of_lt_of_le zero_lt_one hl
  have hn : 1≤R+P := hr.trans (le_add_of_nonneg_right hp)
  have hg (i : A) : ‖g i‖ ≤ R+P := by
    calc
      _ ≤ ‖f i‖ + ‖f i - g i‖ := by simpa using (norm_sub_le (f i) (f i-g i))
      _ ≤ _ := add_le_add (hf i) ((he i).trans (div_le_self hp hl))
  refine (norm_prod_difference_bound univ f g hn (div_nonneg hp hL.le)
    (fun i => (hf i).trans (le_add_of_nonneg_right hp)) hg he).trans ?_
  rw [card_univ]
  have hc' : (Fintype.card A:ℝ) ≤ 8 := by exact_mod_cast hc
  have hn' : 0 ≤ R+P := zero_le_one.trans hn
  exact mul_le_mul (mul_le_mul_of_nonneg_right hc' (by positivity))
    (pow_le_pow_right₀ hn hc) (by positivity) (by positivity)

private theorem finite_wick_rate {n : ℕ} (hn : n≤8) {T : ℝ} (ht : 1<T) (hl : 1≤Real.log T)
    (b : Fin n→ℝ) (G : Fin n→ℝ→ℂ) {C C₁ : ℚ} (hC : 1≤C) (hC₁ : 1≤C₁)
    (hb : ∀i,0≤b i) (hu : ∀i,b i≤2) (hG : ∀i x,‖G i x‖≤(C:ℝ))
    (hd : ∀i, ContDiff ℝ 1 (G i)) (hD : ∀i x, ‖deriv (G i) x‖≤(C₁:ℝ))
    (hs : ∀i,Function.support (G i)⊆Set.Icc (-b i) (b i)) :
    ‖finitePrimeWick T b G - mixedWick G‖ ≤
      2^64 * (8 * (diagPairQ C C₁:ℝ) * ((diagRowQ C:ℝ) + (diagPairQ C C₁:ℝ))^8) / Real.log T := by
  let R := (diagRowQ C:ℝ)
  let P := (diagPairQ C C₁:ℝ)
  have hr : 1 ≤ R := by dsimp [R]; exact_mod_cast diagRowQ_one hC
  have hp : 0 ≤ P := by
    have h : 0≤C := zero_le_one.trans hC
    have h' : 0≤C₁ := zero_le_one.trans hC₁
    unfold P diagPairQ
    positivity
  have hl₀ : 0<Real.log T := lt_of_lt_of_le zero_lt_one hl
  have hr₀ : 0≤R := zero_le_one.trans hr
  rw [finitePrimeWick,mixedWick,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine (diag_sum_cap (diag_card hn) _ (by positivity : 0≤8*(P/Real.log T)*(R+P)^8) ?_).trans_eq ?_
  · intro s
    by_cases hpair : IsPairPartition s
    · simp only [ite_eq_left hpair,dite_eq_left hpair]
      apply diag_product (diag_quot_card hn s) _ _ hr hp hl
      · intro c
        exact (norm_sum_le _ _).trans (diag_block_mass hn ht hl b G hC hb hu hG s c)
      · intro c
        let e := (Fintype.equivFinOfCardEq (hpair c)).symm
        have he : (∑ p,blockRow T b G s c p) =
            primeDiagonal T (fun k => b (e k).val) (fun k => G (e k).val) := by
          unfold blockRow
          simp_rw [←localPrimeRow_reindex e]
          apply pair_local_total
          exact single_le_sum (f:=fun i => ⌊T^(b i)⌋₊) (fun _ _ => Nat.zero_le _) (mem_univ (e 0).val)
        rw [he]
        exact diag_pair_error ht hl _ _ hC hC₁ (fun k => hu (e k).val)
          (fun k => hG (e k).val) (fun k => hd (e k).val) (fun k => hD (e k).val) (fun k => hs (e k).val)
    · simp only [ite_eq_right hpair,dite_eq_right hpair,sub_zero,norm_zero]
      positivity
  · change ((2^64:ℕ):ℝ) * (8*(P/Real.log T)*(R+P)^8) = 2^64*(8*P*(R+P)^8)/Real.log T
    push_cast
    ring

theorem prime_diagonal_rate {n : ℕ} (hn : n≤4) {T : ℝ} (ht : 1<T) (hl : 1≤Real.log T)
    (b : Fin n→ℝ) (G : Fin n→ℝ→ℂ) {C C₁ : ℚ} (hC : 1≤C) (hC₁ : 1≤C₁)
    (hb : ∀i,0≤b i) (hu : ∀i,b i≤2) (hG : ∀i x,‖G i x‖≤(C:ℝ))
    (hd : ∀i, ContDiff ℝ 1 (G i)) (hD : ∀i x, ‖deriv (G i) x‖≤(C₁:ℝ))
    (hs : ∀i,Function.support (G i)⊆Set.Icc (-b i) (b i)) :
    ‖primeDiagonal T b G - mixedWick G‖ ≤ (diagErrorQ C C₁:ℝ)/Real.log T := by
  have hu' : n≤8 := by omega
  refine (norm_sub_le_norm_sub_add_norm_sub _ (finitePrimeWick T b G) _).trans
    ((add_le_add (diag_wick_rate hu' ht hl b G hC hb hu hG)
      (finite_wick_rate hu' ht hl b G hC hC₁ hb hu hG hd hD hs)).trans_eq ?_)
  rw [←add_div,diagErrorQ]
  push_cast
  rfl

#print axioms prime_diagonal_rate
end Work2.Arithmetic
