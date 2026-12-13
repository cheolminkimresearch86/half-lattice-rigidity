module

public import Work2.PrimeBlockFactor
public import Work2.PrimeCollision
public import Work2.W13FiniteWick

@[expose] public section

/-! Finite Wick comparison before taking T to infinity. For every order this
keeps the true restricted prime rows and compares the full diagonal with the
independent pair-block product, with one explicit remainder per partition. -/
noncomputable section
open Finset Classical Filter
open scoped Topology
namespace Work2.Arithmetic

local instance {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _
local instance (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _

def IsPairPartition {A : Type*} [Fintype A] (s : Setoid A) :=
  ∀ c : Quotient s,Fintype.card (LabelBlock s c)=2

private theorem norm_injective_rows {B P : Type*} [Fintype B] [Fintype P] (F : B→P→ℂ) :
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

def blockCollisionError {B P : Type*} [Fintype B] [Fintype P] (F : B→P→ℂ) : ℝ :=
  ∑ i : B,∑ j : B,if i≠j then
    (∑ p,‖F i p‖*‖F j p‖)*(∏ k : OtherBlocks i j,∑ p,‖F k.val p‖) else 0

/-- All pairings use disjoint sets of label indices and independent prime
choices. The row of each pair still includes all integer prime powers. -/
def finitePrimeWick {n : ℕ} (T : ℝ) (b : Fin n→ℝ) (G : Fin n→ℝ→ℂ) : ℂ :=
  ∑ s : Setoid (Fin n), if IsPairPartition s then ∏ c,∑ p,blockRow T b G s c p else 0

def primePartitionError {n : ℕ} (T : ℝ) (b : Fin n→ℝ) (G : Fin n→ℝ→ℂ) : ℝ :=
  ∑ s : Setoid (Fin n), if IsPairPartition s then blockCollisionError (blockRow T b G s)
    else ∏ c,∑ p,‖blockRow T b G s c p‖

private theorem sum_sigma_instance {A : Type*} [Fintype A] {B : A→Type*} [∀ a,Fintype (B a)]
    (I : Fintype (Sigma B)) (w : Sigma B→ℂ) :
    (∑ x ∈ @Finset.univ (Sigma B) I,w x) = ∑ a,∑ b,w ⟨a,b⟩ := by
  have hi : I=Sigma.instFintype := Subsingleton.elim _ _
  subst I
  exact Fintype.sum_sigma w

theorem prime_diagonal_wick_error {n : ℕ} (T : ℝ) (b : Fin n→ℝ) (G : Fin n→ℝ→ℂ) :
    ‖primeDiagonal T b G - finitePrimeWick T b G‖ ≤ primePartitionError T b G := by
  rw [primeDiagonal_block_factor,finitePrimeWick,primePartitionError]
  rw [sum_sigma_instance _ (fun x : PatternChoice (Fin n) (Fin (maxMode T b+1)) =>
    ∏ c,blockRow T b G x.1 c (x.2 c)),←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum;intro s _
  by_cases hs : IsPairPartition s
  · simp only [if_pos hs]
    rw [norm_sub_rev]
    exact pair_collision_removal (blockRow T b G s)
  · simp only [if_neg hs,sub_zero]
    exact norm_injective_rows (blockRow T b G s)

private theorem finite_zero_sum {A : Type*} [Fintype A] (f : A→ℝ→ℝ)
    (h : ∀i,Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun t => ∑ i,f i t) atTop (𝓝 0) := by
  simpa only [sum_const_zero] using tendsto_finsetSum (f:=f) (a:=fun _ => 0) univ (fun i _ => h i)

private theorem collision_zero {B : Type*} [Fintype B] {P : ℝ→Type*} [∀t,Fintype (P t)]
    (R : (t : ℝ)→B→P t→ℂ)
    (hb : ∀i,∃ K : ℝ,∀ᶠ t in atTop,(∑ p,‖R t i p‖)≤K)
    (hc : ∀i j,i≠j→Tendsto (fun t => ∑ p,‖R t i p‖*‖R t j p‖) atTop (𝓝 0)) :
    Tendsto (fun t => blockCollisionError (R t)) atTop (𝓝 0) := by
  unfold blockCollisionError
  apply finite_zero_sum;intro i
  apply finite_zero_sum;intro j
  by_cases hd : i≠j
  · simp only [if_pos hd]
    exact vanishing_bounded_product (fun t (k : OtherBlocks i j) => ∑ p,‖R t k.val p‖) _
      (fun t k => sum_nonneg (fun _ _ => norm_nonneg _))
      (fun t => sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (fun k => hb k.val) (hc i j hd)
  · simp [hd]

/-- All non-pair partitions disappear and prime-name collisions disappear in
the pair partitions once their actual finite row masses satisfy the listed
estimates. This theorem records the closure step separately from proving the
analytic estimates for these rows. -/
theorem diagonal_wick_of_row_estimates {n : ℕ} (b : Fin n→ℝ) (G : Fin n→ℝ→ℂ)
    (hb : ∀ (s : Setoid (Fin n)) (c : Quotient s), ∃ K : ℝ,∀ᶠ t in atTop,
      (∑ p,‖blockRow t b G s c p‖)≤K)
    (hs : ∀ (s : Setoid (Fin n)), ¬IsPairPartition s → ∃ c : Quotient s,
      Tendsto (fun t => ∑ p,‖blockRow t b G s c p‖) atTop (𝓝 0))
    (hc : ∀ (s : Setoid (Fin n)), IsPairPartition s → ∀ i j : Quotient s, i≠j →
      Tendsto (fun t => ∑ p,‖blockRow t b G s i p‖*‖blockRow t b G s j p‖) atTop (𝓝 0)) :
    Tendsto (fun t => primeDiagonal t b G - finitePrimeWick t b G) atTop (𝓝 0) := by
  let M (s : Setoid (Fin n)) (t : ℝ) (c : Quotient s) := ∑ p,‖blockRow t b G s c p‖
  have hn (s t c) : 0≤M s t c := sum_nonneg (fun _ _ => norm_nonneg _)
  have hP (s : Setoid (Fin n)) : Tendsto (fun t : ℝ =>
      if IsPairPartition s then blockCollisionError (blockRow t b G s)
      else ∏ c,M s t c) atTop (𝓝 0) := by
    by_cases hp : IsPairPartition s
    · simp only [if_pos hp]
      exact collision_zero (fun t => blockRow t b G s) (hb s) (hc s hp)
    · simp only [if_neg hp]
      obtain ⟨c,hc⟩ := hs s hp
      exact vanishing_member_product (M s) (hn s) (hb s) c hc
  have H : Tendsto (fun t => primePartitionError t b G) atTop (𝓝 0) := by
    exact finite_zero_sum _ hP
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun t => norm_nonneg _) (fun t => prime_diagonal_wick_error t b G) H)

#print axioms diagonal_wick_of_row_estimates
#print axioms prime_diagonal_wick_error
end Work2.Arithmetic
