module

public import Work2.W12CountCells
public import Work2.ArithmeticPhysicalBase

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Qualitative uniform bounds for labeled physical height cells and far scaled cells.
This retains both signs, all lower-height labels and both possible endpoints. -/
noncomputable section
open Set Finset Filter Classical
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W10

def physicalCellConstant (D : ℝ) : ℝ :=
  2*(Fintype.card LowLabel:ℝ)+2*(Fintype.card (BaseLabel (phi 10)):ℝ)+20*D

theorem physicalCell_fixed (rh : RiemannHypothesis) (h : normalizedCounting)
    {D : ℝ} (hD : 1≤D) (hunit : ∀ t : ℝ,(stripCount t (t+1):ℝ)≤D*Real.log (|t|+3)) (u : ℝ) :
    ((physicalClosedCell h u).card:ℝ) ≤ physicalCellConstant D*(1+Real.log (2+|u|)) := by
  let small : ℝ := 2*(Fintype.card LowLabel:ℝ)+2*(Fintype.card (BaseLabel (phi 10)):ℝ)
  let C := small+20*D
  have hD0 := zero_le_one.trans hD
  have hsmall : 0≤small := by dsimp [small];positivity
  have hC : 0≤C := by dsimp [C];positivity
  let A := physicalClosedCell h u
  have hw : 0≤Real.log (2+|u|) := Real.log_nonneg (by linarith [abs_nonneg u])
  by_cases hb : |u|≤5
  · have sub : A ⊆ (univ : Finset LowSigned).disjSum ((univ : Finset Bool) ×ˢ highPrefix h 10) := by
      intro p hp
      cases p with
      | inl => simp
      | inr p =>
        have H := (height_interval ((mem_physicalClosedCell h _ _).mp hp)).2
        rw [abs_high] at H
        simp only [Finset.inr_mem_disjSum,Finset.mem_product,Finset.mem_univ,true_and]
        exact (mem_highPrefix h (by norm_num)).2 (by linarith)
    have hh : A.card≤2*Fintype.card LowLabel + 2*Fintype.card (BaseLabel (phi 10)) := by
      simpa [LowSigned,high_card] using Finset.card_le_card sub
    have H : (A.card:ℝ)≤2*(Fintype.card LowLabel:ℝ)+2*(Fintype.card (BaseLabel (phi 10)):ℝ) := by exact_mod_cast hh
    exact H.trans ((show small≤C by dsimp [C];linarith).trans (le_mul_of_one_le_right hC (by linarith)))
  · let S := |u|-2
    let T := |u|+1
    have hs1 : 1≤S := by dsimp [S];linarith
    have hst : S≤T := by dsimp [S,T];linarith
    let J := highPrefix h T \ highPrefix h S
    have hsub : highPrefix h S⊆highPrefix h T := fun i hi=>
      (mem_highPrefix h (hs1.trans hst)).2 (((mem_highPrefix h hs1).mp hi).trans hst)
    have sub : A⊆(univ : Finset LowSigned).disjSum ((univ : Finset Bool) ×ˢ J) := by
      intro p hp
      cases p with
      | inl => simp
      | inr p =>
        have HH := height_interval ((mem_physicalClosedCell h _ _).mp hp)
        rw [abs_high] at HH
        simp only [Finset.inr_mem_disjSum,Finset.mem_product,Finset.mem_univ,true_and,J,Finset.mem_sdiff]
        exact ⟨(mem_highPrefix h (hs1.trans hst)).2 HH.2,
          fun hmem=>by have H := (mem_highPrefix h hs1).mp hmem;dsimp [S] at H;linarith [HH.1]⟩
    have hA : A.card≤2*Fintype.card LowLabel+2*J.card := by
      simpa [LowSigned] using Finset.card_le_card sub
    have hAr : (A.card:ℝ)≤2*(Fintype.card LowLabel:ℝ)+2*(J.card:ℝ) := by exact_mod_cast hA
    have hd : (J.card:ℝ)=(Fintype.card (BaseLabel (phi T)):ℝ)-(Fintype.card (BaseLabel (phi S)):ℝ) := by
      rw [show J.card=(highPrefix h T).card-(highPrefix h S).card from Finset.card_sdiff_of_subset hsub,
        Nat.cast_sub (Finset.card_le_card hsub),high_card,high_card]
    have H := count_padded rh hD hunit (zero_le_one.trans hs1) 3 (T:=T) (by dsimp [S,T];norm_num <;> linarith)
    have hcount := stripCount_add rh (by norm_num : (0:ℝ)≤1) hs1 hst
    rw [←base_card_as_strip rh hs1,←base_card_as_strip rh (hs1.trans hst)] at hcount
    have hr : (J.card:ℝ)=(stripCount S T:ℝ) := by
      have e : (Fintype.card (BaseLabel (phi S)):ℝ)+(stripCount S T:ℝ)=(Fintype.card (BaseLabel (phi T)):ℝ) := by exact_mod_cast hcount
      linarith
    have hcomp : Real.log (S+(3:ℕ)+3) ≤ 2*(1+Real.log (2+|u|)) := by
      have hlog := Real.log_le_log (by dsimp [S];linarith [abs_nonneg u] : 0<S+(3:ℕ)+3)
        (by dsimp [S];linarith [abs_nonneg u] : S+(3:ℕ)+3 ≤ 2*(2+|u|))
      rw [Real.log_mul (by norm_num) (by positivity)] at hlog
      linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
    have hprod := mul_le_mul_of_nonneg_left hcomp (by positivity : 0≤(3:ℝ)*D)
    have hbase : 2*(Fintype.card LowLabel:ℝ)≤small := by dsimp [small];linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (BaseLabel (phi 10)))]
    have hbase' := le_mul_of_one_le_right hsmall (show 1≤1+Real.log (2+|u|) by linarith)
    change (A.card:ℝ)≤_
    rw [hr] at hAr
    norm_num at H hprod
    change (A.card:ℝ) ≤ (small+20*D)*(1+Real.log (2+|u|))
    nlinarith [mul_nonneg hD0 hw]
theorem physical_cells_of_source (rh : RiemannHypothesis) (hc : SourceCount) :
    ∃ C : ℝ, 0≤C ∧ ∀ u : ℝ,
      ((physicalClosedCell (normalizedCounting_of_source rh hc) u).card:ℝ) ≤ C*(1+Real.log (2+|u|)) := by
  obtain ⟨D,hD,hu⟩ := hc.local_count
  have hD0 := zero_le_one.trans hD
  exact ⟨_,by unfold physicalCellConstant;positivity,physicalCell_fixed rh _ hD hu⟩

theorem physical_far_of_source (rh : RiemannHypothesis) (hc : SourceCount) :
    ∃ C : ℝ, 0≤C ∧ ∀ {a T s : ℝ}, 1≤a → 0<T → s∈Icc (T/2) (3*T) →
      ∀ j : ℤ, a*T/4≤|(j:ℝ)+1/2| →
        ((scaledPhysicalCell (normalizedCounting_of_source rh hc) a s j).card:ℝ) ≤ C*(1+Real.log (2+|(j:ℝ)|)) := by
  obtain ⟨D,hD,hu⟩ := physical_cells_of_source rh hc
  refine ⟨16*D,by positivity,?_⟩
  intro a T s ha hT hs j hj
  let h := normalizedCounting_of_source rh hc
  let u := s+(j:ℝ)/a
  have upper := hu u
  have hcard : ((scaledPhysicalCell h a s j).card:ℝ) ≤ ((physicalClosedCell h u).card:ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hpos : 0<a := by linarith
  have hT' : T≤4*(|(j:ℝ)|+1/2) := by
    have HH := abs_add_le (j:ℝ) (1/2)
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)] at HH
    nlinarith [mul_le_mul_of_nonneg_right ha hT.le]
  have hb : |u|≤13*(1+|(j:ℝ)|) := by
    have H := abs_add_le s ((j:ℝ)/a)
    rw [abs_of_nonneg (by linarith [hs.1] : 0≤s),abs_div,abs_of_pos hpos] at H
    dsimp only [u]
    linarith [div_le_self (abs_nonneg (j:ℝ)) ha, hs.2,abs_nonneg (j:ℝ)]
  have hl := Real.log_le_log (by positivity : 0<2+|u|) (show 2+|u|≤15*(2+|(j:ℝ)|) by linarith [abs_nonneg (j:ℝ)])
  rw [Real.log_mul (by norm_num) (by positivity)] at hl
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : 0<(15:ℝ))
  have hj' := Real.log_nonneg (show 1≤2+|(j:ℝ)| by linarith [abs_nonneg (j:ℝ)])
  have H : 1+Real.log (2+|u|)≤16*(1+Real.log (2+|(j:ℝ)|)) := by linarith
  exact hcard.trans (upper.trans ((mul_le_mul_of_nonneg_left H hD).trans_eq (by ring)))

#print axioms physical_cells_of_source
#print axioms physical_far_of_source
end Work2.Arithmetic.CountBridge
