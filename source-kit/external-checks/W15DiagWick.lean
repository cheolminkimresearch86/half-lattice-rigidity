module

public import W15DiagCap

@[expose] public section

/-! A finite comparison with independent pair rows. The named-prime collision
term is charged once for each ordered pair, retaining the repeated-prime loss. -/
noncomputable section
open Finset Classical
namespace Work2.Arithmetic
local instance {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _
local instance (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _

private theorem diag_collision {n : ℕ} {T : ℝ} (ht : 1<T) (hl : 1≤Real.log T)
    (b : Fin n→ℝ) (G : Fin n→ℝ→ℂ) {C : ℚ} (hC : 1≤C)
    (hG : ∀i x,‖G i x‖≤(C:ℝ)) (s : Setoid (Fin n)) (hs : IsPairPartition s)
    (i j : Quotient s) :
    (∑ p,‖blockRow T b G s i p‖*‖blockRow T b G s j p‖)
      ≤ (diagRowQ C:ℝ)/Real.log T := by
  let e := (Fintype.equivFinOfCardEq (hs i)).symm
  let f := (Fintype.equivFinOfCardEq (hs j)).symm
  have H := pair_named_collision ht (fun k => b (e k).val) (fun k => b (f k).val)
    (fun k => G (e k).val) (fun k => G (f k).val) (fun _ => (C:ℝ)) (fun _ => (C:ℝ))
    (fun k => hG (e k).val) (fun k => hG (f k).val) (maxMode T b+1)
  have re (p : ℕ) := localPrimeRow_reindex e T (fun k => b k.val) (fun k => G k.val) p
  have rf (p : ℕ) := localPrimeRow_reindex f T (fun k => b k.val) (fun k => G k.val) p
  have hk : 131072*C^4 ≤ diagRowQ C :=
    (le_add_of_nonneg_left (by positivity)).trans (diagRowQ_ge hC)
  have hk' : 131072*(C:ℝ)^4 ≤ (diagRowQ C:ℝ) := by exact_mod_cast hk
  have hk'' : 4*(C:ℝ)*C*(4*C*C)*(2*(2*4:ℝ)^4) ≤ (diagRowQ C:ℝ) :=
    (show (4*(C:ℝ)*C*(4*C*C)*(2*(2*4:ℝ)^4)) = 131072*(C:ℝ)^4 by ring).le.trans hk'
  have hL : 0 < Real.log T := lt_of_lt_of_le zero_lt_one hl
  have H' := H.trans ((div_le_div_of_nonneg_right hk'' (by positivity)).trans
    (div_le_div_of_nonneg_left (le_trans (by positivity) hk') hL (le_self_pow₀ hl (by decide : 4≠0))))
  simpa only [blockRow,re,rf] using H'

private theorem prod_suppressed {A : Type*} [Fintype A] (hc : Fintype.card A ≤ 8)
    (w : A→ℝ) {M E : ℝ} (hm : 1≤M) (he : 0≤E) (hw : ∀i,0≤w i) (hb : ∀i,w i≤M)
    (i : A) (hi : w i ≤ E) :
    (∏ j,w j) ≤ E * M^8 := by
  rw [←mul_prod_erase _ _ (mem_univ i)]
  refine mul_le_mul hi ?_ (prod_nonneg fun j _ => hw j) he
  refine (prod_le_prod₀ (fun j _ => hw j) (fun j _ => hb j)).trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ hm ((card_erase_le ..).trans (by simpa using hc))

private theorem diag_collision_cap {B P : Type*} [Fintype B] [Fintype P]
    (f : B→P→ℂ) (hcard : Fintype.card B≤8) {R E : ℝ} (hr : 1≤R) (he : 0≤E)
    (hb' : ∀c, (∑ p,‖f c p‖)≤R) (hcol : ∀i j, (∑ p,‖f i p‖*‖f j p‖)≤E) :
    blockCollisionError f ≤ 8*(8*(E*R^8)) := by
  have hr₀ : 0 ≤ R := zero_le_one.trans hr
  let w (c : B) := ∑ p,‖f c p‖
  have hw (c) : 0 ≤ w c := sum_nonneg fun _ _ => norm_nonneg _
  unfold blockCollisionError
  refine (diag_sum_cap hcard _ (show 0≤8*(E*R^8) by positivity) ?_).trans_eq (by norm_num)
  intro i
  refine (diag_sum_cap hcard _ (show 0≤E*R^8 by positivity) ?_).trans_eq (by norm_num)
  intro j
  split
  · refine mul_le_mul (hcol i j) ?_
      (prod_nonneg fun k _ => hw k.val) he
    exact diag_prod_cap ((Fintype.card_subtype_le (fun k => k≠i ∧ k≠j)).trans hcard)
      (fun k => w k.val) hr (fun k => hw k.val) (fun k => hb' k.val)
  · positivity

theorem diag_wick_rate {n : ℕ} (hn : n≤8) {T : ℝ} (ht : 1<T) (hl : 1≤Real.log T)
    (b : Fin n→ℝ) (G : Fin n→ℝ→ℂ) {C : ℚ} (hC : 1≤C) (hb : ∀i,0≤b i)
    (hu : ∀i,b i≤2) (hG : ∀i x,‖G i x‖≤(C:ℝ)) :
    ‖primeDiagonal T b G - finitePrimeWick T b G‖ ≤
      2^64 * (64 * (diagRowQ C:ℝ) * (diagRowQ C:ℝ)^8) / Real.log T := by
  let R := (diagRowQ C:ℝ)
  let E := R / Real.log T
  have hr : 1 ≤ R := by dsimp [R]; exact_mod_cast diagRowQ_one hC
  have hr₀ : 0 ≤ R := zero_le_one.trans hr
  have hl₀ : 0 < Real.log T := lt_of_lt_of_le zero_lt_one hl
  have he : 0≤E := div_nonneg hr₀ hl₀.le
  apply (prime_diagonal_wick_error T b G).trans
  unfold primePartitionError
  refine (diag_sum_cap (diag_card hn) _ (show (0:ℝ) ≤ 8*(8*(E*R^8)) by positivity) ?_).trans_eq ?_
  · intro s
    have hcard := diag_quot_card hn s
    let w (c : Quotient s) := ∑ p,‖blockRow T b G s c p‖
    have hw (c) : 0 ≤ w c := sum_nonneg fun _ _ => norm_nonneg _
    have hb' (c) : w c ≤ R := diag_block_mass hn ht hl b G hC hb hu hG s c
    by_cases hp : IsPairPartition s
    · rw [ite_eq_left hp]
      exact diag_collision_cap (blockRow T b G s) hcard hr he hb' (diag_collision ht hl b G hC hG s hp)
    · rw [ite_eq_right hp]
      obtain ⟨c,hc⟩ := not_forall.mp hp
      exact (prod_suppressed hcard w hr he hw hb' c (diag_nonpair_mass hn ht hl b G hC hG s c hc)).trans
        (by linarith [show 0 ≤ E*R^8 by positivity])
  · change ((2^64:ℕ):ℝ)*(8*(8*(R/Real.log T*R^8)))=2^64*(64*R*R^8)/Real.log T
    push_cast
    ring

#print axioms diag_wick_rate
end Work2.Arithmetic
