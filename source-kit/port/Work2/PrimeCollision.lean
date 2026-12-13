module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic

@[expose] public section

/-! Collision removal for independent choices of primes on paired blocks.
Each pair of colliding block indices contributes the product of the shared-prime
absolute row and the independent absolute rows of the remaining blocks. -/
noncomputable section
open Finset Classical
namespace Work2.Arithmetic

abbrev OtherBlocks {B : Type*} (i j : B) := {k : B // k≠i ∧ k≠j}

private def collisionEquiv {B P : Type*} {i j : B} (hne : i≠j) :
    {f : B→P // f i=f j} ≃ P × (OtherBlocks i j→P) where
  toFun f := ⟨f.1 i,fun k => f.1 k.1⟩
  invFun q := ⟨fun k => if h : k≠i ∧ k≠j then q.2 ⟨k,h⟩ else q.1,by simp [hne]⟩
  left_inv f := by
    apply Subtype.ext
    funext k
    by_cases hi : k=i
    · subst k;simp
    by_cases hj : k=j
    · subst k;simpa using f.2
    simp [hi,hj]
  right_inv q := by
    apply Prod.ext
    · simp
    · funext k;simp [k.2.1,k.2.2]

private theorem prod_split {B : Type*} [Fintype B] {i j : B} (hne : i≠j) (g : B→ℝ) :
    (∏ k,g k) = g i*g j*(∏ k : OtherBlocks i j,g k.1) := by
  let s := (univ.erase i).erase j
  have hh : (∏ k ∈ s,g k) = ∏ k : OtherBlocks i j,g k.1 :=
    Finset.prod_subtype s (by intro k;simp [s,and_comm]) g
  have he := Finset.prod_erase_mul (s:=univ) g (mem_univ i)
  have hj := Finset.prod_erase_mul (s:=univ.erase i) g (by simpa using Ne.symm hne : j∈univ.erase i)
  change (∏ k ∈ s,g k)*g j = _ at hj
  rw [←he,←hj,hh];ring

theorem double_choice_sum {B P : Type*} [Fintype B] [Fintype P] {i j : B} (hne : i≠j)
    (w : B→P→ℝ) :
    (∑ f : B→P, if f i=f j then ∏ k,w k (f k) else 0) =
      (∑ p,w i p*w j p)*(∏ k : OtherBlocks i j,∑ p,w k.1 p) := by
  let e := collisionEquiv (P:=P) hne
  rw [←Finset.sum_filter,Finset.sum_subtype (p:=fun f : B→P => f i=f j) (univ.filter fun f : B→P => f i=f j) (fun f => by simp) (fun f : B→P => ∏ k,w k (f k)),←e.symm.sum_comp]
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ p : P, ∑ z : OtherBlocks i j→P, (w i p*w j p)*(∏ k,w k.1 (z k)) := by
      apply sum_congr rfl;intro p _
      apply sum_congr rfl;intro z _
      rw [prod_split hne]
      simp [e,collisionEquiv,hne]
      exact Or.inl (prod_congr rfl (fun k _ => by simp [k.2.1,k.2.2]))
    _ = _ := by simp only [←mul_sum,←Fintype.prod_sum,←sum_mul]

private theorem sum_emb {B P : Type*} [Fintype B] [Fintype P] (F : (B→P)→ℂ) :
    (∑ f : B ↪ P,F f) = ∑ f : B→P,if Function.Injective f then F f else 0 := by
  let e : (B ↪ P) ≃ {f : B→P // Function.Injective f} :=
    ⟨fun f => ⟨f,f.injective⟩,fun f => ⟨f.1,f.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [←sum_filter,Finset.sum_subtype (p:=fun f : B→P => Function.Injective f) (univ.filter Function.Injective) (fun f => by simp) F,←e.sum_comp]
  rfl

theorem pair_collision_removal {B P : Type*} [Fintype B] [Fintype P] (F : B→P→ℂ) :
    ‖(∏ b,∑ p,F b p) - ∑ f : B ↪ P,∏ b,F b (f b)‖ ≤
      ∑ i : B,∑ j : B, if h : i≠j then
        (∑ p,‖F i p‖*‖F j p‖)*(∏ k : OtherBlocks i j,∑ p,‖F k.1 p‖) else 0 := by
  let w (b : B) (p : P) := ‖F b p‖
  let S (f : B→P) := ∏ b,w b (f b)
  let W (f : B→P) (i j : B) : ℝ := if i≠j ∧ f i=f j then S f else 0
  have hw f i j : 0≤W f i j := by unfold W S w;split <;> positivity
  have hu (f : B→P) : (if Function.Injective f then 0 else S f) ≤ ∑ i : B,∑ j : B,W f i j := by
    split
    · exact sum_nonneg (fun i _ => sum_nonneg (fun j _ => hw f i j))
    rename_i hf
    obtain ⟨i,j,he,hn⟩ : ∃ i j, f i=f j ∧ i≠j := by
      by_contra! H
      exact hf H
    calc
      _ = W f i j := by simp [W,hn,he]
      _ ≤ ∑ j,W f i j := single_le_sum (fun j _ => hw f i j) (mem_univ j)
      _ ≤ _ := single_le_sum (fun i _ => sum_nonneg (fun j _ => hw f i j)) (mem_univ i)
  rw [Fintype.prod_sum,sum_emb (fun f => ∏ b,F b (f b)),←sum_sub_distrib]
  calc
    _ ≤ ∑ f : B→P,‖(∏ b,F b (f b))-(if Function.Injective f then ∏ b,F b (f b) else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ f : B→P,∑ i : B,∑ j : B,W f i j := by
      apply sum_le_sum;intro f _
      by_cases h : Function.Injective f <;> simpa [h,S,w,norm_prod] using hu f
    _ = _ := by
      rw [sum_comm];apply sum_congr rfl;intro i _
      rw [sum_comm];apply sum_congr rfl;intro j _
      by_cases h : i≠j
      · simpa [W,S,h,w] using double_choice_sum h w
      · simp [W,h]

#print axioms double_choice_sum
#print axioms pair_collision_removal
end Work2.Arithmetic
