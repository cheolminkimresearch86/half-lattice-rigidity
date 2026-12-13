module

public import Work2.W8RobustTripleEnvelope
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

/-! Summing by the six possible orders of 0,i,j. If their successive
spacings are a,b, the largest spacing is n=a+b. The row sum telescopes
against a discrete harmonic primitive. This gives both the total triple
envelope and its logarithmic tail. -/
noncomputable section
open Set Finset
open scoped ENNReal
namespace Work2.W8

def gridTriple (p : ℤ × ℤ) := gridWeight p.1 * gridWeight p.2 * gridWeight (p.1-p.2)

private def weightN (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
private def ordered (e : Fin 6) (a b : ℕ) : ℤ × ℤ :=
  ![((a:ℤ),(a:ℤ)+b),((a:ℤ)+b,(a:ℤ)),(-(a:ℤ),(b:ℤ)),((b:ℤ),-(a:ℤ)),
     (-((a:ℤ)+b),-(a:ℤ)),(-(a:ℤ),-((a:ℤ)+b))] e

private lemma covers (p : ℤ × ℤ) : ∃ e a b, ordered e a b=p := by
  obtain ⟨i,j⟩ := p
  by_cases hi : 0 ≤ i
  · by_cases hj : 0 ≤ j
    · by_cases h : i ≤ j
      · exact ⟨0,i.toNat,(j-i).toNat,Prod.ext (by change (i.toNat:ℤ)=i; omega) (by change (i.toNat:ℤ)+(j-i).toNat=j; omega)⟩
      · exact ⟨1,j.toNat,(i-j).toNat,Prod.ext (by change (j.toNat:ℤ)+(i-j).toNat=i; omega) (by change (j.toNat:ℤ)=j; omega)⟩
    · exact ⟨3,(-j).toNat,i.toNat,Prod.ext (by change (i.toNat:ℤ)=i; omega) (by change -((-j).toNat:ℤ)=j; omega)⟩
  · by_cases hj : 0 ≤ j
    · exact ⟨2,(-i).toNat,j.toNat,Prod.ext (by change -((-i).toNat:ℤ)=i; omega) (by change (j.toNat:ℤ)=j; omega)⟩
    · by_cases h : i ≤ j
      · exact ⟨4,(-j).toNat,(j-i).toNat,Prod.ext (by change -(((-j).toNat:ℤ)+(j-i).toNat)=i; omega) (by change -((-j).toNat:ℤ)=j; omega)⟩
      · exact ⟨5,(-i).toNat,(i-j).toNat,Prod.ext (by change -((-i).toNat:ℤ)=i; omega) (by change -(((-i).toNat:ℤ)+(i-j).toNat)=j; omega)⟩

private lemma ordered_shape (e : Fin 6) (a b : ℕ) :
    gridTriple (ordered e a b) = weightN a*weightN b*weightN (a+b) ∧
    max (ordered e a b).1.natAbs (ordered e a b).2.natAbs  ≤  a+b := by
  have ha : (0:ℝ) ≤ a := by positivity
  have hb : (0:ℝ) ≤ b := by positivity
  have extra : |-(a:ℝ)+ -(b:ℝ)|=(a:ℝ)+b := by rw [←neg_add,abs_neg,abs_of_nonneg (add_nonneg ha hb)]
  have exti : (-(a:ℤ)+ -(b:ℤ)).natAbs=a+b := by rw [←neg_add,Int.natAbs_neg,←Nat.cast_add];rfl
  have ab : ((a:ℤ)+(b:ℤ)).natAbs=a+b := by rw [←Nat.cast_add];rfl
  fin_cases e <;>
    norm_num [ordered,gridTriple,gridWeight,weightN,Matrix.cons_val,abs_of_nonneg ha,abs_of_nonneg hb,
    abs_of_nonneg (add_nonneg ha hb),abs_of_nonpos (show -(a:ℝ)-b ≤ 0 by linarith),
    show (a:ℝ)-(a+b)= -b by ring,show (-(a:ℝ)-b) = -(a+b) by ring,
    show -((a:ℝ)+b)+a= -b by ring,show -(a:ℝ)+((a:ℝ)+b)=b by ring,
    add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc,Int.natAbs_neg] <;> try simp only [extra,exti,ab,add_assoc,le_refl,and_true,true_and,or_true,true_or] <;> try omega

private abbrev Slots := Σ n : ℕ, Fin (n+1) × Fin 6
private def readSlot (z : Slots) := ordered z.2.2 z.2.1 (z.1-z.2.1)
private lemma readSlot_surj : Function.Surjective readSlot := by
  intro p
  obtain ⟨e,a,b,h⟩ := covers p
  refine ⟨⟨a+b,⟨⟨a,by omega⟩,e⟩⟩,?_⟩
  simpa [readSlot] using! h

private def row (n : ℕ) : ℝ := 2*(harmonic (n+1):ℝ)/(((n:ℝ)+1)*(n+2))
def primitive (n : ℕ) : ℝ := 2*(1+(harmonic (n+1):ℝ))/((n:ℝ)+1)

private lemma hsum (n : ℕ) : (∑ i : Fin (n+1), weightN i) = (harmonic (n+1):ℝ) := by
  rw [Fin.sum_univ_eq_sum_range weightN]
  simp [harmonic,weightN,Rat.cast_sum,Rat.cast_inv]

private lemma sum_row (n : ℕ) : (∑ a : Fin (n+1), weightN a * weightN (n-a) * weightN n) = row n := by
  have hc (a : Fin (n+1)) : weightN a*weightN (n-a)*weightN n =
      (weightN a + weightN (n-a))/(((n:ℝ)+1)*(n+2)) := by
    have he : ((n-a:ℕ):ℝ)=(n:ℝ)-a := Nat.cast_sub (by omega)
    dsimp [weightN]
    rw [he]
    have hp : (0:ℝ)<(n:ℝ)-a+1 := by rw [←he]; positivity
    field_simp <;> ring
  simp_rw [hc]
  rw [←sum_div,sum_add_distrib,hsum]
  have hr : (∑ a : Fin (n+1), weightN (n-a)) = ∑ a : Fin (n+1), weightN a := by
    simpa [Fin.revPerm, Fin.val_rev, Nat.succ_sub_succ_eq_sub] using! (Equiv.sum_comp (Fin.revPerm (n:=n+1)) (fun a : Fin (n+1)=>weightN a))
  rw [hr,hsum,row]; ring

private lemma row_diff (n : ℕ) : row n  ≤  primitive n-primitive (n+1) := by
  let H : ℝ := harmonic (n+1)
  let q : ℝ := (n:ℝ)+1
  have hq : 0<q := by dsimp [q]; positivity
  have hq' : 0<q+1 := by linarith
  have hs : (harmonic ((n+1)+1):ℝ)=H+1/(q+1) := by
    rw [harmonic_succ (n+1)]; push_cast; dsimp [q,H]; ring
  unfold row primitive
  rw [hs]
  change 2*H/(q*((n:ℝ)+2)) ≤ 2*(1+H)/q-2*(1+(H+1/(q+1)))/((↑(n+1:ℕ):ℝ)+1)
  rw [show (n:ℝ)+2=q+1 by dsimp [q]; ring,show (↑(n+1:ℕ):ℝ)+1=q+1 by simp [q]]
  rw [le_sub_iff_add_le,←sub_nonneg]
  have he : 2*(1+H)/q-(2*H/(q*(q+1))+2*(1+(H+1/(q+1)))/(q+1)) = 2/(q*(q+1)^2) := by
    field_simp <;> ring
  rw [he]; positivity

private lemma primitive_nonneg (n : ℕ) : 0 ≤ primitive n := by
  have hn : (0:ℚ) ≤ harmonic (n+1) := Finset.sum_nonneg (fun i _ => by positivity)
  have hn' : (0:ℝ) ≤ (harmonic (n+1):ℝ) := by exact_mod_cast hn
  unfold primitive
  positivity

private lemma tsum_rows (m : ℕ) : (∑' n : ℕ, ENNReal.ofReal (if m ≤ n then row n else 0))
     ≤  ENNReal.ofReal (primitive m) := by
  have aux (N : ℕ) : (∑ n ∈ range N, if m ≤ n then row n else 0) + primitive (max N m)  ≤  primitive m := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      by_cases h : m ≤ N
      · rw [if_pos h,max_eq_left (by omega)]
        rw [max_eq_left h] at ih
        linarith [row_diff N]
      · rw [if_neg h,max_eq_right (by omega)]
        simpa [max_eq_right (by omega : N ≤ m)] using! ih
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  rw [←ENNReal.ofReal_sum_of_nonneg]
  · exact ENNReal.ofReal_le_ofReal (by linarith [aux N,primitive_nonneg (max N m)])
  · intro n _
    split_ifs
    · rw [←sum_row]; apply Finset.sum_nonneg; intro a _; unfold weightN; positivity
    · norm_num

theorem gridTriple_tail (m : ℕ) :
    (∑' p : ℤ × ℤ, if m ≤ max p.1.natAbs p.2.natAbs then ENNReal.ofReal (gridTriple p) else 0)  ≤ 
      6*ENNReal.ofReal (primitive m) := by
  let F (p : ℤ×ℤ) := if m ≤ max p.1.natAbs p.2.natAbs then ENNReal.ofReal (gridTriple p) else 0
  apply (ENNReal.tsum_le_tsum_comp_of_surjective readSlot_surj F).trans
  rw [ENNReal.tsum_sigma']
  calc
    _  ≤  ∑' n : ℕ, 6*ENNReal.ofReal (if m ≤ n then row n else 0) := by
      apply ENNReal.tsum_le_tsum; intro n
      rw [ENNReal.tsum_prod',tsum_fintype]
      calc
        _  ≤  ∑ a : Fin (n+1), ∑' e : Fin 6, ENNReal.ofReal (if m ≤ n then weightN a*weightN (n-a)*weightN n else 0) := by
          apply Finset.sum_le_sum; intro a _
          apply ENNReal.tsum_le_tsum; intro e
          have H := ordered_shape e a (n-a)
          have eq : (a:ℕ)+(n-a) = n := by omega
          rw [eq] at H
          dsimp [F,readSlot]
          by_cases h : m ≤ max (ordered e a (n-a)).1.natAbs (ordered e a (n-a)).2.natAbs
          · rw [if_pos h,if_pos (h.trans H.2),H.1]
          · rw [if_neg h]; exact zero_le
        _ = _ := by
          simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
          congr 1
          by_cases h:m ≤ n
          · simp only [if_pos h]; rw [←ENNReal.ofReal_sum_of_nonneg, sum_row]
            intro a _; unfold weightN; positivity
          · simp [h]
    _  ≤  _ := by rw [ENNReal.tsum_mul_left]; gcongr; apply tsum_rows

theorem gridTriple_total : (∑' p : ℤ×ℤ, ENNReal.ofReal (gridTriple p))  ≤  24 := by
  have h := gridTriple_tail 0
  norm_num [primitive,harmonic] at h
  exact h

/-- A direct upper bound in the manuscript's real cutoff parameter. -/
theorem gridTriple_log_tail {M : ℝ} (hM : 12 ≤ M) :
    (∑' p : ℤ×ℤ, if ⌈M/4⌉₊ ≤ max p.1.natAbs p.2.natAbs then ENNReal.ofReal (gridTriple p) else 0) ≤
      ENNReal.ofReal (100*(2+Real.log M)/M) := by
  let m := ⌈M/4⌉₊
  apply (gridTriple_tail m).trans
  rw [show (6:ℝ≥0∞)=ENNReal.ofReal 6 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hm0 : (M/4)≤(m:ℝ) := Nat.le_ceil _
  have hm1 : (m:ℝ) < M/4+1 := Nat.ceil_lt_add_one (by linarith)
  have hmp : 0 < (m:ℝ)+1 := by positivity
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have H := harmonic_le_one_add_log (m+1)
  push_cast at H
  have hl := Real.log_le_log hmp (show (m:ℝ)+1≤M by linarith)
  unfold primitive
  rw [mul_div_assoc',div_le_div_iff₀ hmp (by linarith)]
  have hN : 6*(2*(1+(harmonic (m+1):ℝ))) ≤ 12*(2+Real.log M) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hN (show 0≤M by linarith),
    mul_le_mul_of_nonneg_left hm0 (show 0≤100*(2+Real.log M) by positivity)]

#print axioms gridTriple_log_tail
#print axioms gridTriple_tail
#print axioms gridTriple_total
end Work2.W8
