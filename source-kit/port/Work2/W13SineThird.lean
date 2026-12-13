module

public import Work2.W13SineCycle

@[expose] public section
/-! The Fourier overlap in a three-cycle and the vanishing of its
third connected frequency kernel inside the strict total band. -/
noncomputable section
open MeasureTheory Finset Set
namespace Work2.Arithmetic

private theorem perimeter (a b c : ℝ) :
    2*(max a (max b c)-min a (min b c))=|a-b|+|b-c|+|c-a| := by
  rcases le_total a b with h | h <;> rcases le_total b c with k | k <;>
    rcases le_total a c with l | l <;>
    simp_all [max_def,min_def,abs_sub_comm,abs_of_nonneg,abs_of_nonpos] <;> linarith

theorem sine_three_overlap (a b c : ℝ) (hw : |a-b|+|b-c|+|c-a|<2) :
    (∫ u : ℝ,sineBandIndicator (u+a)*sineBandIndicator (u+b)*sineBandIndicator (u+c)) =
      ((1-(|a-b|+|b-c|+|c-a|)/2:ℝ):ℂ) := by
  let x : Fin 3 → ℝ := ![a,b,c]
  obtain ⟨lo,_,hl⟩ := exists_min_image univ x univ_nonempty
  obtain ⟨hi,_,hh⟩ := exists_max_image univ x univ_nonempty
  have hL : x lo = min a (min b c) := by
    apply le_antisymm
    · exact le_min (hl 0 (mem_univ _)) (le_min (hl 1 (mem_univ _)) (hl 2 (mem_univ _)))
    · fin_cases lo <;> simp [x] <;> grind
  have hH : x hi = max a (max b c) := by
    apply le_antisymm
    · fin_cases hi <;> simp [x] <;> grind
    · exact max_le (hh 0 (mem_univ _)) (max_le (hh 1 (mem_univ _)) (hh 2 (mem_univ _)))
  have he : x hi-x lo=(|a-b|+|b-c|+|c-a|)/2 := by rw [hL,hH];linarith [perimeter a b c]
  have H := sine_cycle_overlap x lo hi (fun i => hl i (mem_univ _)) (fun i => hh i (mem_univ _))
    (by linarith)
  rw [he] at H
  simpa [Fin.prod_univ_three,x,mul_assoc] using H

theorem sine_third_connected_kernel (u v w : ℝ) (hz : u+v+w=0) (hw : |u|+|v|+|w|<2) :
    (1:ℂ)-((1-|u|:ℝ):ℂ)-((1-|v|:ℝ):ℂ)-((1-|w|:ℝ):ℂ)+
      2*(∫ s : ℝ,sineBandIndicator (s+0)*sineBandIndicator (s+u)*sineBandIndicator (s+(u+v)))=0 := by
  have hh : |(0:ℝ)-u|+|u-(u+v)|+|u+v-0|=|u|+|v|+|w| := by
    rw [zero_sub,abs_neg,show u-(u+v)=-v by ring,abs_neg,sub_zero,show u+v=-w by linarith,abs_neg]
  rw [sine_three_overlap 0 u (u+v) (hh.trans_lt hw),hh]
  push_cast
  ring

/-- Integrated third connected frequency expression, with three different
amplitudes and their individual strict bandwidth allocations. -/
theorem sine_third_frequency_integral {a b c : ℝ} (hband : a+b+c<2)
    (F G H : ℝ → ℂ) (hf : Function.support F ⊆ Icc (-a) a)
    (hg : Function.support G ⊆ Icc (-b) b) (hh : Function.support H ⊆ Icc (-c) c) :
    (∫ q : ℝ×ℝ, let u := q.1; let v := q.2; let w := -(u+v)
      F u*G v*H w*((1:ℂ)-((1-|u|:ℝ):ℂ)-((1-|v|:ℝ):ℂ)-((1-|w|:ℝ):ℂ)+
        2*(∫ s : ℝ,sineBandIndicator (s+0)*sineBandIndicator (s+u)*sineBandIndicator (s+(u+v))))) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with q
  simp only [Pi.zero_apply]
  by_cases hu : F q.1=0
  · simp [hu]
  by_cases hv : G q.2=0
  · simp [hv]
  by_cases hw : H (-(q.1+q.2))=0
  · simp only [hw,mul_zero,zero_mul]
  have hu' := abs_le.mpr (hf hu)
  have hv' := abs_le.mpr (hg hv)
  have hw' := abs_le.mpr (hh hw)
  have hz := sine_third_connected_kernel q.1 q.2 (-(q.1+q.2)) (by ring) (by linarith)
  simp only [hz,mul_zero]

#print axioms sine_third_frequency_integral
#print axioms sine_three_overlap
#print axioms sine_third_connected_kernel
end Work2.Arithmetic
