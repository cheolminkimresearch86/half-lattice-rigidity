module

public import W15DiagConstants

@[expose] public section

/-! The absolute bound uses the actual finite prime rows. The row estimates
retain prime powers and the reduction to unrestricted assignments is only
made after applying the triangle inequality. -/
noncomputable section
open Finset Classical Filter
open scoped Topology
namespace Work2.Arithmetic

local instance {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _
local instance (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _

theorem diag_card {n : ℕ} (hn : n≤8) : Fintype.card (Setoid (Fin n)) ≤ 2^64 := by
  let E := fun s : Setoid (Fin n) => fun i j => decide (s.r i j)
  have hi : Function.Injective E := by
    intro a b h
    apply Setoid.ext
    intro i j
    have hh := congrFun (congrFun h i) j
    simpa [E] using hh
  apply (Fintype.card_le_of_injective E hi).trans
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (show n*n≤64 from Nat.mul_le_mul hn hn)

theorem diag_quot_card {n : ℕ} (hn : n≤8) (s : Setoid (Fin n)) :
    Fintype.card (Quotient s) ≤ 8 := by
  apply (Fintype.card_le_of_surjective (Quotient.mk s) Quotient.mk_surjective).trans
  simpa using hn

theorem diag_sum_cap {A : Type*} [Fintype A] {N : ℕ} (hc : Fintype.card A ≤ N)
    (f : A→ℝ) {M : ℝ} (hm : 0≤M) (hf : ∀i, f i ≤ M) :
    (∑ i, f i) ≤ (N:ℝ)*M := by
  calc
    _ ≤ ∑ _ : A, M := sum_le_sum (fun i _ => hf i)
    _ = (Fintype.card A:ℝ)*M := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hm

theorem diag_prod_cap {A : Type*} [Fintype A] (hc : Fintype.card A ≤ 8)
    (f : A→ℝ) {M : ℝ} (hm : 1≤M) (h0 : ∀ i,0≤f i) (hf : ∀i, f i ≤ M) :
    (∏ i, f i) ≤ M^8 := by
  calc
    _ ≤ ∏ _ : A, M := prod_le_prod₀ (fun i _ => h0 i) (fun i _ => hf i)
    _ = M ^ Fintype.card A := by simp
    _ ≤ _ := pow_le_pow_right₀ hm hc

theorem diag_nonpair_mass {n : ℕ} (hn : n≤8) {T : ℝ} (ht : 1<T) (hl : 1≤Real.log T)
    (b : Fin n→ℝ) (G : Fin n→ℝ→ℂ) {C : ℚ} (hC : 1≤C)
    (hG : ∀i x,‖G i x‖≤(C:ℝ)) (s : Setoid (Fin n)) (c : Quotient s)
    (hc : Fintype.card (LabelBlock s c)≠2) :
    (∑ p,‖blockRow T b G s c p‖) ≤ (diagRowQ C:ℝ)/Real.log T := by
  let A := LabelBlock s c
  let N := maxMode T b+1
  have hL : 0 < Real.log T := by linarith
  have hrow : 1 ≤ (diagRowQ C:ℝ) := by exact_mod_cast diagRowQ_one hC
  by_cases h1 : Fintype.card A=1
  · let e := (Fintype.equivFinOfCardEq h1).symm
    have hzero (p : Fin N) : blockRow T b G s c p=0 := by
      unfold blockRow
      rw [←localPrimeRow_reindex e]
      exact actual_singleton_zero ..
    simp only [hzero,norm_zero,sum_const_zero]
    exact div_nonneg (by linarith) hL.le
  · let e := (Fintype.equivFin A).symm
    have hpos : 0<Fintype.card A := by
      obtain ⟨i,hi⟩ := Quotient.exists_rep c
      exact Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
    have hu : Fintype.card A ≤ 8 := by
      refine (Fintype.card_le_of_injective (fun i : A => (i.val:Fin n)) Subtype.val_injective).trans ?_
      simpa using hn
    have hr : 3≤Fintype.card A := by
      have hn : Fintype.card A≠2 := hc
      omega
    have H := large_named_mass hr ht (fun i => b (e i).val) (fun i => G (e i).val)
      (fun _ => (C:ℝ)) (fun i => hG (e i).val) N
    have re (p : ℕ) := localPrimeRow_reindex e T (fun i : A => b i.val) (fun i : A => G i.val) p
    have hk : diagLargeQ C (Fintype.card A) ≤ diagRowQ C := by
      exact (single_le_sum (f:=diagLargeQ C) (fun i _ => diagLargeQ_nonneg hC i)
        (mem_range.mpr (by omega : Fintype.card A < 9))).trans
        (le_add_of_nonneg_left (by positivity))
    have hk' : largeConstant (fun _ : Fin (Fintype.card A) => (C:ℝ)) ≤ (diagRowQ C:ℝ) := by
      have hh := (Rat.cast_le (K:=ℝ)).mpr hk
      unfold diagLargeQ at hh
      push_cast at hh
      simpa only [largeConstant,primeGroupConstant,prod_const,card_univ,Fintype.card_fin] using hh
    have H' := H.trans ((div_le_div_of_nonneg_right hk' (by positivity)).trans
      (div_le_div_of_nonneg_left (by linarith) hL (le_self_pow₀ hl hpos.ne')))
    simpa only [blockRow,N,re] using H'

theorem diag_block_mass {n : ℕ} (hn : n≤8) {T : ℝ} (ht : 1<T) (hl : 1≤Real.log T)
    (b : Fin n→ℝ) (G : Fin n→ℝ→ℂ) {C : ℚ} (hC : 1≤C) (hb : ∀i,0≤b i)
    (hu : ∀i,b i≤2) (hG : ∀i x,‖G i x‖≤(C:ℝ)) (s : Setoid (Fin n)) (c : Quotient s) :
    (∑ p,‖blockRow T b G s c p‖) ≤ (diagRowQ C:ℝ) := by
  by_cases h2 : Fintype.card (LabelBlock s c)=2
  · let e := (Fintype.equivFinOfCardEq h2).symm
    have H := pair_named_mass ht hl (fun i => b (e i).val) (fun _ => (C:ℝ))
      (hb (e 0).val) (fun i => G (e i).val) (fun i => hG (e i).val) (maxMode T b+1)
    have re (p : ℕ) := localPrimeRow_reindex e T (fun i => b i.val) (fun i => G i.val) p
    have hx : (b (e 0).val)^2/2+10*b (e 0).val+128 ≤ 150 := by
      nlinarith [hu (e 0).val,hb (e 0).val]
    have hk : 300*C^2 ≤ diagRowQ C := (le_add_of_nonneg_left zero_le_one).trans
      ((le_add_of_nonneg_right (by positivity)).trans (diagRowQ_ge hC))
    have hk' : 300*(C:ℝ)^2 ≤ (diagRowQ C:ℝ) := by exact_mod_cast hk
    have H' := H.trans (le_trans (mul_le_mul_of_nonneg_left hx
      (show (0:ℝ)≤2*((C:ℝ)*C) from mul_nonneg (by norm_num) (mul_self_nonneg _)))
      ((show (2:ℝ)*((C:ℝ)*C)*150=300*(C:ℝ)^2 by ring).le.trans hk'))
    simpa only [blockRow,re] using H'
  · exact (diag_nonpair_mass hn ht hl b G hC hG s c h2).trans
      (div_le_self (by exact_mod_cast zero_le_one.trans (diagRowQ_one hC)) hl)

private theorem cap_injective_rows {B P : Type*} [Fintype B] [Fintype P] (F : B→P→ℂ) :
    ‖∑ f : B ↪ P, ∏ j,F j (f j)‖ ≤ ∏ j,∑ p,‖F j p‖ := by
  let u (f : B→P) := ∏ j,‖F j (f j)‖
  have hi : Function.Injective (fun f : B ↪ P => (f : B→P)) :=
    fun _ _ h => Function.Embedding.ext (congrFun h)
  calc
    _ ≤ ∑ f : B ↪ P,‖∏ j,F j (f j)‖ := norm_sum_le _ _
    _ = ∑ f : B ↪ P,u f := by simp only [u,norm_prod]
    _ = ∑ f ∈ univ.image (fun t : B ↪ P => (t:B→P)),u f :=
      (Finset.sum_image (f:=u) (g:=fun t : B ↪ P => (t:B→P)) (fun _ _ _ _ h => hi h)).symm
    _ ≤ ∑ f : B→P,u f := sum_le_univ_sum_of_nonneg (fun f => prod_nonneg fun j _ => norm_nonneg _)
    _ = _ := (Fintype.prod_sum (fun j p => ‖F j p‖)).symm

private theorem cap_sigma_instance {A : Type*} [Fintype A] {B : A→Type*} [∀ a,Fintype (B a)]
    (I : Fintype (Sigma B)) (w : Sigma B→ℂ) :
    (∑ x ∈ @Finset.univ (Sigma B) I,w x) = ∑ a,∑ b,w ⟨a,b⟩ := by
  have hi : I=Sigma.instFintype := Subsingleton.elim _ _
  subst I
  exact Fintype.sum_sigma w

theorem prime_diagonal_cap {n : ℕ} (hn : n≤8) {T : ℝ} (ht : 1<T) (hl : 1≤Real.log T)
    (b : Fin n→ℝ) (G : Fin n→ℝ→ℂ) {C : ℚ} (hC : 1≤C) (hb : ∀i,0≤b i)
    (hu : ∀i,b i≤2) (hG : ∀i x,‖G i x‖≤(C:ℝ)) :
    ‖primeDiagonal T b G‖≤(diagCapQ C:ℝ) := by
  have hrow : 1 ≤ (diagRowQ C:ℝ) := by exact_mod_cast diagRowQ_one hC
  rw [primeDiagonal_block_factor,cap_sigma_instance _ (fun x : PatternChoice (Fin n) (Fin (maxMode T b+1)) =>
    ∏ c,blockRow T b G x.1 c (x.2 c))]
  apply (norm_sum_le _ _).trans
  unfold diagCapQ
  push_cast
  have H (s : Setoid (Fin n)) := diag_prod_cap (diag_quot_card hn s)
    (fun c => ∑ p,‖blockRow T b G s c p‖) hrow
    (fun c => sum_nonneg fun p _ => norm_nonneg _) (diag_block_mass hn ht hl b G hC hb hu hG s)
  refine (diag_sum_cap (diag_card hn) _ (by positivity : (0:ℝ)≤(diagRowQ C:ℝ)^8) ?_).trans_eq ?_
  · intro s
    exact (cap_injective_rows (blockRow T b G s)).trans (H s)
  · push_cast
    norm_num

#print axioms prime_diagonal_cap
end Work2.Arithmetic
