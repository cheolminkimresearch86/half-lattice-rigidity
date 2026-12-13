module

public import Work2.SineBandDefinition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Tactic

@[expose] public section

/-! Frequency geometry of a cycle in the sine determinant. A closed sequence
of increments with total variation less than two has oscillation less than one.
Its unit-band overlap therefore has no positive-part truncation. -/
noncomputable section
open MeasureTheory Set Finset
namespace Work2.Arithmetic

theorem closed_subset_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (hz : ∑ i,v i = 0) (s : Finset ι) :
    |∑ i ∈ s,v i| ≤ (∑ i,|v i|)/2 := by
  have h := Finset.sum_add_sum_compl s v
  rw [hz] at h
  have he : ∑ i ∈ sᶜ,v i = -(∑ i ∈ s,v i) := by linarith
  have h₁ := Finset.abs_sum_le_sum_abs v s
  have h₂ := Finset.abs_sum_le_sum_abs v sᶜ
  rw [he,abs_neg] at h₂
  linarith [Finset.sum_add_sum_compl s (fun i => |v i|)]

theorem closed_chain_diff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (hz : ∑ i,v i=0) {a b : Finset ι} (hab : a ⊆ b ∨ b ⊆ a) :
    |(∑ i ∈ b,v i)-(∑ i ∈ a,v i)| ≤ (∑ i,|v i|)/2 := by
  rcases hab with e | e
  · have h := Finset.sum_sdiff e (f:=v)
    rw [show (∑ i ∈ b,v i)-(∑ i ∈ a,v i) = ∑ i ∈ b\a,v i by linarith]
    exact closed_subset_half v hz _
  · rw [abs_sub_comm]
    have h := Finset.sum_sdiff e (f:=v)
    rw [show (∑ i ∈ a,v i)-(∑ i ∈ b,v i) = ∑ i ∈ a\b,v i by linarith]
    exact closed_subset_half v hz _

theorem sine_cycle_overlap {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (lo hi : ι) (hl : ∀ i,x lo≤x i) (hh : ∀ i,x i≤x hi)
    (hw : x hi-x lo≤1) :
    (∫ u : ℝ, ∏ i,sineBandIndicator (u+x i)) = (1-(x hi-x lo):ℝ) := by
  classical
  let a := -(1/2:ℝ)-x lo
  let b := (1/2:ℝ)-x hi
  have hab : a ≤ b := by dsimp [a,b];linarith
  have ident (u : ℝ) : (∏ i,sineBandIndicator (u+x i)) =
      (Icc a b).indicator (fun _ => (1:ℂ)) u := by
    by_cases h : u ∈ Icc a b
    · rw [indicator_of_mem h]
      apply Finset.prod_eq_one
      intro i _
      have hm : u+x i ∈ Icc (-(1/2:ℝ)) (1/2) := by
        obtain ⟨h1,h2⟩ := h
        dsimp [a,b] at h1 h2
        exact ⟨by linarith [hl i],by linarith [hh i]⟩
      simp only [sineBandIndicator,Cutoffs.box,Set.indicator_of_mem hm,Pi.one_apply,Complex.ofReal_one]
    · rw [indicator_of_notMem h]
      have h' : u+x lo ∉ Icc (-(1/2:ℝ)) (1/2) ∨ u+x hi ∉ Icc (-(1/2:ℝ)) (1/2) := by
        by_contra! H
        apply h
        exact ⟨by dsimp [a];linarith [H.1.1],by dsimp [b];linarith [H.2.2]⟩
      rcases h' with e | e
      · exact Finset.prod_eq_zero (Finset.mem_univ lo) (by simp only [sineBandIndicator,Cutoffs.box,Set.indicator_of_notMem e,Complex.ofReal_zero])
      · exact Finset.prod_eq_zero (Finset.mem_univ hi) (by simp only [sineBandIndicator,Cutoffs.box,Set.indicator_of_notMem e,Complex.ofReal_zero])
  simp_rw [ident]
  rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def,Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  simp [a,b,Algebra.smul_def]
  push_cast
  ring

/-- An arbitrary finite chain of partial sums of a closed frequency vector.
The strict l¹ band removes the positive part in the cycle intersection length. -/
theorem closed_cycle_band {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (v : ι → ℝ) (hz : ∑ i,v i=0) (hb : ∑ i,|v i|<2)
    (S : κ → Finset ι) (hc : ∀ j k,S j ⊆ S k ∨ S k ⊆ S j) :
    let x := fun j => ∑ i ∈ S j,v i
    ∃ lo hi, (∀ j,x lo≤x j ∧ x j≤x hi) ∧
      0 < 1-(x hi-x lo) ∧
      (∫ u : ℝ, ∏ j,sineBandIndicator (u+x j))=((1-(x hi-x lo):ℝ):ℂ) := by
  classical
  intro x
  obtain ⟨lo,_,hl⟩ := exists_min_image univ x univ_nonempty
  obtain ⟨hi,_,hh⟩ := exists_max_image univ x univ_nonempty
  have H := closed_chain_diff v hz (hc lo hi)
  change |x hi-x lo|≤_ at H
  have ht : x hi-x lo<1 := by linarith [le_abs_self (x hi-x lo)]
  exact ⟨lo,hi,fun j => ⟨hl j (mem_univ _),hh j (mem_univ _)⟩,by linarith,
    sine_cycle_overlap x lo hi (fun j => hl j (mem_univ _)) (fun j => hh j (mem_univ _)) ht.le⟩

#print axioms closed_cycle_band
#print axioms closed_chain_diff
#print axioms sine_cycle_overlap
end Work2.Arithmetic
