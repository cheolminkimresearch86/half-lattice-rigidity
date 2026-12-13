module

public import Work2.MimicPairs

@[expose] public section

/-! Phase-averaged covariances of each of the actual C, B, P and J_d laws. -/
noncomputable section
open MeasureTheory Set
namespace Work2.Sharpness

def componentCov (c : Component) (j : ℤ) : ℝ := ∑ p : Fin 4, fixedPair c p j / 4

private theorem offset_product (t s : ℤ) : parity t * parity s = parity (s-t) := by
  simp only [parity]
  split_ifs <;> norm_num <;> omega

private theorem c_mean (p : Fin 4) (j : ℤ) :
    offset (.inl 0) (-(p.val:ℤ)) * offset (.inl 0) (j-p.val) = parity j/4 := by
  simp only [offset, show (0:Fin 3) ≠ 1 by decide, if_false]
  rw [div_mul_div_comm, offset_product]
  ring_nf

private theorem far_blocks (p : Fin 4) (j : ℤ) (hj : j ≤ -4 ∨ 4 ≤ j) :
    (-(p.val:ℤ))/4 ≠ (j-p.val)/4 := by have := p.isLt; omega

private theorem c_close (j : ℤ) (h : -3 ≤ j) (h' : j ≤ 3) :
    componentCov (.inl 0) j = parity j/4 +
      (if j=0 then 1/2 else if j=2 ∨ j = -2 then -1/4 else 0) := by
  interval_cases j <;> norm_num [componentCov, Fin.sum_univ_four, fixedPair, offset, noise,
    coinIndex, parity, show ((3:Fin 4).val:ℤ)=3 by rfl] <;> decide

theorem componentCov_C (j : ℤ) :
    componentCov (.inl 0) j = parity j/4 +
      (if j=0 then 1/2 else if j=2 ∨ j = -2 then -1/4 else 0) := by
  by_cases hj : j ≤ -4 ∨ 4 ≤ j
  · have hw (p : Fin 4) : fixedPair (.inl 0) p j = parity j/4 := by
      simp [fixedPair,coinIndex,far_blocks p j hj,c_mean]
    simp [componentCov,hw,show j≠0 by omega,show j≠2 by omega,show j ≠ -2 by omega]
    ring
  · exact c_close j (by omega) (by omega)

theorem componentCov_B (j : ℤ) :
    componentCov (.inl 1) j = if j=0 then 1/4 else
      if j=1 ∨ j = -1 then -3/16 else if j=2 ∨ j = -2 then 1/8 else
      if j=3 ∨ j = -3 then -1/16 else 0 := by
  by_cases hj : j ≤ -4 ∨ 4 ≤ j
  · have hw (p : Fin 4) : fixedPair (.inl 1) p j = 0 := by
      simp [fixedPair,offset,coinIndex,far_blocks p j hj]
    simp [componentCov,hw,show j≠0 by omega,show j≠1 by omega,show j ≠ -1 by omega,
      show j≠2 by omega,show j ≠ -2 by omega,show j≠3 by omega,show j ≠ -3 by omega]
  · have h : -3 ≤ j := by omega
    have h' : j ≤ 3 := by omega
    interval_cases j <;> norm_num [componentCov,Fin.sum_univ_four,fixedPair,offset,noise,
      coinIndex,parity,show ((3:Fin 4).val:ℤ)=3 by rfl] <;> decide

theorem componentCov_P (j : ℤ) : componentCov (.inl 2) j = parity j/4 := by
  have hw (p : Fin 4) : fixedPair (.inl 2) p j = parity j/4 := by
    simp only [fixedPair,offset,noise,show (2:Fin 3) ≠ 1 by decide,
      show (2:Fin 3) ≠ 0 by decide,if_false,mul_zero,ite_self,add_zero]
    rw [div_mul_div_comm,offset_product]
    ring_nf
  simp [componentCov,hw]
  ring

private theorem j_zero (n : ℕ) (p : Fin 4) : fixedPair (.inr n) p 0 = 1/4 := by
  simp [fixedPair,offset,noise,parity]
  split_ifs <;> norm_num

private theorem j_diff (n : ℕ) (p : Fin 4) (j : ℤ)
    (h : j≠0) (hp : j≠2*(n:ℤ)+1) (hm : j ≠ -(2*(n:ℤ)+1)) :
    fixedPair (.inr n) p j = 0 := by
  have hc : coinIndex (.inr n) (-(p.val:ℤ)) ≠ coinIndex (.inr n) (j-p.val) := by
    simp only [coinIndex]
    split_ifs <;> omega
  simp [fixedPair,offset,hc]

private theorem j_pos (n : ℕ) (p : Fin 4) :
    fixedPair (.inr n) p (2*(n:ℤ)+1) = if (p.val:ℤ)%2=0 then -1/4 else 0 := by
  fin_cases p <;> simp [fixedPair,offset,noise,coinIndex,parity, show ((3:Fin 4).val:ℤ)=3 by rfl]
  all_goals try split_ifs
  all_goals norm_num at * <;> omega

private theorem j_neg (n : ℕ) (p : Fin 4) :
    fixedPair (.inr n) p (-(2*(n:ℤ)+1)) = if (p.val:ℤ)%2=0 then 0 else -1/4 := by
  fin_cases p <;> simp [fixedPair,offset,noise,coinIndex,parity, show ((3:Fin 4).val:ℤ)=3 by rfl]
  all_goals try split_ifs
  all_goals norm_num at * <;> omega

theorem componentCov_J (n : ℕ) (j : ℤ) :
    componentCov (.inr n) j = if j=0 then 1/4 else
      if j=2*(n:ℤ)+1 ∨ j = -(2*(n:ℤ)+1) then -1/8 else 0 := by
  by_cases h : j=0
  · simp [h,componentCov,j_zero]; norm_num
  by_cases hp : j=2*(n:ℤ)+1
  · simp [hp,componentCov,j_pos,Fin.sum_univ_four,show ((3:Fin 4).val:ℤ)=3 by rfl,show (2*(n:ℤ)+1) ≠ 0 by omega]
    norm_num
  by_cases hm : j = -(2*(n:ℤ)+1)
  · rw [if_neg h, if_pos (Or.inr hm), hm, componentCov]
    simp_rw [j_neg]
    norm_num [Fin.sum_univ_four,show ((3:Fin 4).val:ℤ)=3 by rfl]
  rw [if_neg h, if_neg (not_or.mpr ⟨hp,hm⟩),componentCov]
  simp [j_diff n _ j h hp hm]

#print axioms componentCov_C
#print axioms componentCov_B
#print axioms componentCov_P
#print axioms componentCov_J
end Work2.Sharpness
