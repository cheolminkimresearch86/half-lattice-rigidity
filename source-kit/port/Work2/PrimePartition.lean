module

public import Work2.PrimeModeGroups
public import Work2.W9PrimeOffDiagonal
public import Mathlib.Data.Setoid.Basic

@[expose] public section

/-! Reindexing finite mode assignments by their equality partition and the
injective choices of prime names for its blocks. -/
noncomputable section
open Finset Classical
namespace Work2.Arithmetic

instance finite_patterns (A : Type*) [Finite A] : Finite (Setoid A) :=
  Finite.of_injective (fun s : Setoid A => s.r) (fun _ _ h => Setoid.ext (fun i j => iff_of_eq (congrFun (congrFun h i) j)))

abbrev PatternChoice (A P : Type*) := (s : Setoid A) × (Quotient s ↪ P)

def patternFunction {A P : Type*} (x : PatternChoice A P) (i : A) : P := x.2 (Quotient.mk x.1 i)

private theorem pattern_ker {A P : Type*} (x : PatternChoice A P) : Setoid.ker (patternFunction x)=x.1 := by
  apply Setoid.ext
  intro i j
  change x.2 (Quotient.mk x.1 i)=x.2 (Quotient.mk x.1 j) ↔ _
  exact x.2.injective.eq_iff.trans Quotient.eq

def patternEquiv (A P : Type*) : PatternChoice A P ≃ (A→P) :=
  Equiv.ofBijective patternFunction (by
    constructor
    · rintro ⟨s,f⟩ ⟨t,g⟩ h
      have he : s=t := (pattern_ker ⟨s,f⟩).symm.trans ((congrArg Setoid.ker h).trans (pattern_ker ⟨t,g⟩))
      subst t
      suffices f=g by subst g;rfl
      ext c
      refine Quotient.inductionOn c ?_
      intro i
      exact congrFun h i
    · intro h
      let f : Quotient (Setoid.ker h) ↪ P := ⟨Quotient.lift h (fun _ _ e => e),by
        intro x y
        refine Quotient.inductionOn₂ x y ?_
        intro a b hab;exact Quotient.sound hab⟩
      exact ⟨⟨_,f⟩,rfl⟩)

noncomputable instance patternChoiceFintype (A P : Type*) [Fintype A] [Fintype P] : Fintype (PatternChoice A P) :=
  Fintype.ofEquiv _ (patternEquiv A P).symm

/-- A finite prime-pattern expansion for any function on the coordinatewise modes. -/
theorem partition_sum {A P Q : Type*} [Fintype A] [Fintype P] [Fintype Q]
    (labels : Q→A→P) (W : Q→ℂ) :
    (∑ q,W q) = ∑ x : PatternChoice A P,∑ q, if labels q=patternFunction x then W q else 0 := by
  classical
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro q _
  rw [←(patternEquiv A P).symm.sum_comp]
  simp [show ∀ f : A→P, patternFunction ((patternEquiv A P).symm f)=f from (patternEquiv A P).apply_symm_apply]

def modePrime {T b : ℝ} (q : PrimeMode T b) : ℕ := (modeInteger q).minFac

def maxMode {r : ℕ} (T : ℝ) (b : Fin r→ℝ) := ∑ i, ⌊T^(b i)⌋₊

def primeName {r : ℕ} {T : ℝ} {b : Fin r→ℝ} (i : Fin r) (q : PrimeMode T (b i)) : Fin (maxMode T b+1) :=
  ⟨modePrime q,Nat.lt_succ_of_le ((Nat.minFac_le (Nat.succ_pos _)).trans
     ((show modeInteger q≤⌊T^(b i)⌋₊ from q.2.isLt).trans
       (single_le_sum (f:=fun i => ⌊T^(b i)⌋₊) (fun j _ => Nat.zero_le _) (mem_univ i))))⟩

theorem primeDiagonal_partition {r : ℕ} (T : ℝ) (b : Fin r→ℝ) (G : Fin r→ℝ→ℂ) :
    primeDiagonal T b G = ∑ x : PatternChoice (Fin r) (Fin (maxMode T b+1)), ∑ q : ∀ i,PrimeMode T (b i),
      if (fun i => primeName i (q i))=patternFunction x ∧ modeProduct q true=modeProduct q false
      then ∏ i, modeCoefficient T (b i) (G i) (q i) else 0 := by
  classical
  rw [primeDiagonal,partition_sum (fun (q : ∀ i,PrimeMode T (b i)) i => primeName i (q i))]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro q _
  split <;> simp_all

/-- Coordinates grouped into the fibers of an arbitrary block map. -/
def ungroupEquiv {A B : Type*} (f : A→B) (M : A→Type*) :
    ((b : B) → (i : {i : A // f i=b}) → M i.1) ≃ ((i : A) → M i) where
  toFun q i := q (f i) ⟨i,rfl⟩
  invFun q _ i := q i.1
  left_inv q := by funext b i;rcases i with ⟨i,rfl⟩;rfl
  right_inv _ := rfl

theorem block_sum_product {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (f : A→B)
    (M : A→Type*) [∀ i,Fintype (M i)] (W : (b : B)→((i : {i : A // f i=b})→M i.1)→ℂ) :
    (∑ q : ∀ i,M i, ∏ b, W b (fun i => q i.1)) = ∏ b, ∑ q, W b q := by
  classical
  rw [Fintype.prod_sum,←(ungroupEquiv f M).symm.sum_comp]
  rfl

#print axioms primeDiagonal_partition
#print axioms block_sum_product
end Work2.Arithmetic
