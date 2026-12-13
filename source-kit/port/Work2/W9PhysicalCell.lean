module

public import Work2.ArithmeticPhysicalBase

public import Work2.W9Unfolding
public import Work2.RiemannCellReduction

@[expose] public section

/-! The printed counting inequality bounds every closed unit interval in
physical height with an explicit constant. Both signs and all analytic
multiplicity labels, including possible small positive zeros, are retained. -/
noncomputable section
open Set Finset Filter Classical
namespace Work2.Arithmetic
open W10

theorem physical_cell_count (hc : PrintedZeroCount) (u : ℝ) :
    ((physicalClosedCell (normalizedCounting_of_printed hc) u).card:ℝ) ≤ 500*(1+Real.log (2+|u|)) := by
  let h := normalizedCounting_of_printed hc
  let A := physicalClosedCell h u
  have hw : 0≤Real.log (2+|u|) := Real.log_nonneg (by linarith [abs_nonneg u])
  have hten := counted_ten_bound hc
  have eqlow : lowPrefix 10=Finset.univ := Finset.filter_true_of_mem (fun p _=>p.1.property.2.1.trans (by norm_num))
  rw [countedAtHeight,eqlow,Finset.card_univ] at hten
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
    change (A.card:ℝ)≤_;linarith
  · let S := |u|-2
    let T := |u|+1
    have hs : Real.exp 1≤S := Real.exp_one_lt_d9.le.trans (by dsimp [S];linarith)
    have hs1 : 1≤S := (Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans hs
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
    have count := prefix_difference hc hs hst
    obtain ⟨z,hz,he⟩ := phi_chord hs1 (hs1.trans hst)
    rw [uIcc_of_le hst] at hz
    have hT : T-S=3 := by dsimp [T,S];ring
    have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (hs1.trans hz.1)) hz.2
    have hup := Real.log_le_log (by dsimp [T];positivity : 0<T) (by dsimp [T];linarith : T≤2+|u|)
    have hl0 := Real.log_nonneg (hs1.trans hz.1)
    have hphi : phi T-phi S≤3*(Real.log T+1) := by
      rw [he,hT]
      refine (div_le_self (by positivity) (by linarith [Real.pi_gt_three] : 1≤2*Real.pi)).trans ?_
      linarith
    have hl : (Fintype.card LowLabel:ℝ)≤200 := by linarith [(Nat.cast_nonneg (Fintype.card (BaseLabel (phi 10))) : (0:ℝ)≤_)]
    change (A.card:ℝ)≤_
    linarith

theorem physical_far_cell_bound (hc : PrintedZeroCount) {a T s : ℝ} (ha : 1≤a) (hT : 0<T)
    (hs : s∈Icc (T/2) (3*T)) (j : ℤ) (hj : a*T/4≤|(j:ℝ)+1/2|) :
    ((scaledPhysicalCell (normalizedCounting_of_printed hc) a s j).card:ℝ) ≤ 8000*(1+Real.log (2+|(j:ℝ)|)) := by
  let h := normalizedCounting_of_printed hc
  let u := s+(j:ℝ)/a
  have upper := physical_cell_count hc u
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
  linarith

#print axioms physical_far_cell_bound
#print axioms physical_cell_count
end Work2.Arithmetic
