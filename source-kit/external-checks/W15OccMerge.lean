module
public import Work2.W13FiberBundle
import all Work2.W13FiberBundle
public import Work2.W14BumpRate
@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! The special form of a collapsed tensor is not needed for the more
general envelope argument. This module also verifies its explicit formula
and sharp frequency bookkeeping, for every positive multiplicity. -/
noncomputable section
open Finset MeasureTheory
open scoped FourierTransform
namespace Work2.Arithmetic

def mergedFactor (q : ℚ) (D r : ℕ) (x : ℝ) : ℂ :=
  modulation q x * (Cutoffs.chi ((1/(D:ℝ))*x) : ℂ)^r

theorem merged_factor_prod {A : Type} [Fintype A]
    (q : A → ℚ) (D : ℕ) (r : A → ℕ) (x : ℝ) :
    ∏ i, mergedFactor (q i) D (r i) x = mergedFactor (∑ i,q i) D (∑ i,r i) x := by
  unfold mergedFactor
  rw [prod_mul_distrib,prod_pow_eq_pow_sum]
  congr 1
  unfold modulation
  rw [← Complex.exp_sum,←sum_mul,←Complex.ofReal_sum,←sum_mul,←mul_sum,Rat.cast_sum]

theorem merged_fiber_budget {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → B) (q : A → ℚ) (D : ℕ) (r : A → ℕ) :
    (∑ c, ∑ i : {i // p i = c},r i.val) = ∑ i,r i ∧
    (∑ c, (|(∑ i : {i // p i = c},q i.val)| +
      ((∑ i : {i // p i = c},r i.val) : ℚ)/D)) ≤ ∑ i,(|q i|+(r i:ℚ)/D) := by
  refine ⟨Fintype.sum_fiberwise p r, ?_⟩
  rw [←Fintype.sum_fiberwise p (fun i => |q i|+(r i:ℚ)/D)]
  apply sum_le_sum
  intro c _
  simp only [sum_add_distrib,Finset.sum_div]
  exact add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _

theorem merged_factor_schwartz (q : ℚ) (D r : ℕ) (hd : 0<D) (hr : 0<r) :
    ∃ f : SchwartzMap ℝ ℂ, (∀ x, f x = mergedFactor q D r x) ∧
      tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Set.Icc (-(|(q:ℝ)|+r/(D:ℝ))) (|(q:ℝ)|+r/(D:ℝ)) := by
  let j : Fin r := ⟨0, hr⟩
  let w : Fin r → ℚ := fun i => if i=j then q else 0
  have ha : 0 < 1/(D:ℝ) := by positivity
  choose g hs he using fun i => taper_shift (w i) _ ha
  obtain ⟨f,hf,heq⟩ := strict_diagonal j (fun i => |(w i:ℝ)| + 1/(D:ℝ)) g hs
  have hw : (∑ i,w i) = q := by simp [w]
  have hb : (∑ i, (|(w i:ℝ)| + 1/(D:ℝ))) = |(q:ℝ)|+r/(D:ℝ) := by
    have haux (i) : |(w i:ℝ)| = if i=j then |(q:ℝ)| else 0 := by
      by_cases h : i=j <;> simp [w,h]
    simp only [haux,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [hb] at hf
  refine ⟨f,?_,hf⟩
  intro x
  have hprod := merged_factor_prod w D (fun _ => 1) x
  rw [hw] at hprod
  simpa [heq,he,mergedFactor] using hprod

theorem merged_factor_envelope (q : ℚ) (D r : ℕ) (hd : 0<D) (hr : 0<r) (x : ℝ) :
    ‖mergedFactor q D r x‖ ≤ 1 ∧ ‖mergedFactor q D r x‖ ≤
      (Cutoffs.decayBudgetQ 4 (1/(D:ℚ)):ℝ)/(1+|x|)^4 := by
  rw [mergedFactor,norm_mul,norm_modulation,one_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Cutoffs.chi_nonneg _)]
  have hl := Cutoffs.chi_nonneg ((1/(D:ℝ))*x)
  have hu := Cutoffs.chi_le_one ((1/(D:ℝ))*x)
  have hp := pow_le_of_le_one hl hu hr.ne'
  have hh := Cutoffs.chi_budget 4 (show 0 < (1/(D:ℚ)) by positivity) x
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] at hh
  exact ⟨hp.trans hu,hp.trans hh⟩

theorem merged_subset_budget {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → B) (q : A → ℚ) (D : ℕ) (r : A → ℕ) (S : Finset B) :
    (∑ c ∈ S, ∑ i : {i // p i = c},r i.val) ≤ ∑ i,r i ∧
    (∑ c ∈ S, (|(∑ i : {i // p i = c},q i.val)| +
      ((∑ i : {i // p i = c},r i.val) : ℚ)/D)) ≤ ∑ i,(|q i|+(r i:ℚ)/D) := by
  obtain ⟨hm,hb⟩ := merged_fiber_budget p q D r
  refine ⟨le_trans ?_ hm.le,le_trans ?_ hb⟩
  · exact sum_le_sum_of_subset (subset_univ _)
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

#print axioms merged_subset_budget
#print axioms merged_factor_prod
#print axioms merged_fiber_budget
#print axioms merged_factor_schwartz
#print axioms merged_factor_envelope
end Work2.Arithmetic
