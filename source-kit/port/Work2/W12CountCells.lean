module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Work2.W12Count
public import Work2.W10ZetaOrder
public import Work2.W9SignedWindows

@[expose] public section

/-! Closed signed unfolded cells and endpoint control from unit physical cells. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Finset
open scoped Topology
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W10
private theorem height_for {A V : ℝ} (hV : phi A≤V) : ∃ T : ℝ, A≤T ∧ phi T=V := by
  obtain ⟨B,hB,hAB⟩ := ((phi_infty.eventually_ge_atTop V).and (eventually_ge_atTop A)).exists
  obtain ⟨T,hT,e⟩ := intermediate_value_Icc hAB (f:=phi) (Real.continuous_mul_log.div_const _).continuousOn ⟨hV,hB⟩
  exact ⟨T,hT.1,e⟩

def signedCellConstant (h : normalizedCounting) (A : ℝ) : ℝ :=
  ((2*((ordinates h).prefixSites (|phi (Real.exp 1)|+3+1)).card : ℕ):ℝ)+2000*A+1

theorem signedCell_fixed (rh : RiemannHypothesis) (h : normalizedCounting)
    {A : ℝ} (hA : 1≤A) (hunit : ∀ t : ℝ,(stripCount t (t+1):ℝ)≤A*Real.log (|t|+3)) (u : ℝ) :
    (((ordinates h).signedClosed u (u+1)).card:ℝ)≤signedCellConstant h A*(1+Real.log (2+|u|)) := by
  have hA0 : 0≤A := zero_le_one.trans hA
  let Y := ordinates h
  let B := |phi (Real.exp 1)|+3
  let small := 2*(Y.prefixSites (B+1)).card
  let C := (small:ℝ)+2000*A+1
  have hC : 0≤C := by dsimp [C];positivity
  change ((Y.signedClosed u (u+1)).card:ℝ)≤C*(1+Real.log (2+|u|))
  have hw : 0≤Real.log (2+|u|) := Real.log_nonneg (by linarith [abs_nonneg u])
  have abs_hi (p : Bool×ℕ) (hp : p∈Y.signedClosed u (u+1)) : Y.y p.2≤ |u|+1 := by
    have hh := (Y.mem_signedClosed _ _ _).1 hp
    rw [←Y.abs_signed p]
    exact abs_le.mpr ⟨by linarith [neg_abs_le u,hh.1],by linarith [le_abs_self u,hh.2]⟩
  by_cases hu : |u|≤B
  · have hin : Y.signedClosed u (u+1) ⊆ Finset.univ ×ˢ Y.prefixSites (B+1) := by
      intro p hp;apply Finset.mem_product.mpr;refine ⟨Finset.mem_univ _,(Y.mem_prefix _ _).2 ?_⟩;linarith [abs_hi p hp]
    have ha : (Y.signedClosed u (u+1)).card ≤ small := by simpa [small] using Finset.card_le_card hin
    have hb : (small:ℝ)≤C := by dsimp [C];linarith
    exact (show ((Y.signedClosed u (u+1)).card:ℝ) ≤ small by exact_mod_cast ha).trans
      (hb.trans (le_mul_of_one_le_right hC (by linarith)))
  · have huB : B < |u| := lt_of_not_ge hu
    obtain ⟨S,hs,hS⟩ := height_for (A:=Real.exp 1) (V:=|u|-2) (by dsimp [B] at huB;linarith [le_abs_self (phi (Real.exp 1))])
    obtain ⟨T,ht,hT⟩ := height_for (A:=S) (V:=|u|+1) (by rw [hS];linarith)
    let U := Y.prefixSites (|u|+1)
    let L := Y.prefixSites (|u|-2)
    have hl : L⊆U := fun i hi => (Y.mem_prefix _ _).2 (by linarith [(Y.mem_prefix i (|u|-2)).1 hi])
    have hin : Y.signedClosed u (u+1) ⊆ Finset.univ ×ˢ (U \ L) := by
      intro p hp;apply Finset.mem_product.mpr;refine ⟨Finset.mem_univ _,mem_sdiff.mpr ⟨(Y.mem_prefix _ _).2 (abs_hi p hp),?_⟩⟩
      intro hinL
      have hy := (Y.mem_prefix _ _).1 hinL
      have hsign := (Y.mem_signedClosed _ _ _).1 hp
      have h := abs_le.mp ((Y.abs_signed p).le)
      rcases abs_cases u with ⟨habs,_⟩|⟨habs,_⟩ <;> rw [habs] at hy <;> linarith [hsign.1,hsign.2,h.1,h.2]
    have hh := Finset.card_le_card hin
    simp only [card_product,card_univ,Fintype.card_bool] at hh
    have hcnt := Finset.card_sdiff_add_card_eq_card hl
    have he (V : ℝ) : (Y.prefixSites V).card=Fintype.card (BaseLabel V) := by
      simpa using Fintype.card_congr (prefixEquiv h V)
    have hs1 : 1≤S := (Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans hs
    have hs0 := zero_le_one.trans hs1
    obtain ⟨z,hz,hch⟩ := phi_chord hs1 (hs1.trans ht)
    rw [uIcc_of_le ht] at hz
    have hlogz := Real.log_nonneg (hs1.trans hz.1)
    rw [hS,hT,eq_div_iff (by positivity)] at hch
    have hwidth : T≤S+(24:ℕ) := by
      norm_num
      nlinarith [Real.pi_lt_four,mul_nonneg (sub_nonneg.mpr ht) hlogz]
    have hcnt := count_padded rh hA hunit hs0 24 hwidth
    have hcard : (Fintype.card (BaseLabel (phi S)))+stripCount S T=Fintype.card (BaseLabel (phi T)) := by
      rw [base_card_as_strip rh hs1,base_card_as_strip rh (hs1.trans ht)]
      exact stripCount_add rh (by norm_num) hs1 ht
    rw [hS,hT,←he,←he] at hcard
    change L.card+stripCount S T=U.card at hcard
    have hsc : (Y.signedClosed u (u+1)).card≤2*stripCount S T := by omega
    have hsc' : ((Y.signedClosed u (u+1)).card:ℝ)≤2*(stripCount S T:ℝ) := by exact_mod_cast hsc
    have htlog : 1≤Real.log T := by simpa using Real.log_le_log (Real.exp_pos 1) (hs.trans ht)
    have htpos : 0<T := (Real.exp_pos _).trans_le (hs.trans ht)
    have htup : T ≤ (2*Real.pi)*(2+|u|) := by
      unfold phi at hT;rw [div_eq_iff (by positivity)] at hT
      nlinarith [mul_le_mul_of_nonneg_left htlog htpos.le,Real.pi_pos]
    have hlarge : S+(24:ℝ)+3≤35*(2+|u|) := by
      nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by linarith [abs_nonneg u] : 0≤2+|u|),abs_nonneg u]
    have hlog := Real.log_le_log (by linarith : 0<S+24+3) hlarge
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog
    have hlog' : Real.log (S+24+3) ≤ 35*(1+Real.log (2+|u|)) := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(35:ℝ))]
    have hprod := mul_le_mul_of_nonneg_left hlog' (by positivity : 0≤(48:ℝ)*A)
    have hconst : 48*A*35≤C := by dsimp [C];nlinarith [Nat.cast_nonneg (α:=ℝ) small]
    have hfinal := mul_le_mul_of_nonneg_right hconst (show 0≤1+Real.log (2+|u|) by linarith)
    norm_num at hcnt
    linarith

theorem signedCellGrowth_of_source (rh : RiemannHypothesis) (hc : SourceCount) :
    (ordinates (normalizedCounting_of_source rh hc)).SignedCellGrowth := by
  obtain ⟨A,hA,hu⟩ := hc.local_count
  have hA0 := zero_le_one.trans hA
  exact ⟨_,by unfold signedCellConstant;positivity,signedCell_fixed rh _ hA hu⟩

theorem endpoint_count_of_source (rh : RiemannHypothesis) (hc : SourceCount) :
    ∃ C : ℝ, 0≤C ∧ ∀ {a b V r : ℝ}, 0≤V → 0≤r → b-a≤r → |a|≤V+r →
      (((ordinates (normalizedCounting_of_source rh hc)).signedClosed a b).card:ℝ)≤
        8*C*(1+r)^2*(1+Real.log (2+V)) := by
  obtain ⟨C,hC,hg⟩ := signedCellGrowth_of_source rh hc
  exact ⟨C,hC,fun hV hr hab ha => Ordinates.endpoint_cell_count _ C hC hg hV hr hab ha⟩

#print axioms signedCellGrowth_of_source
#print axioms endpoint_count_of_source
end Work2.Arithmetic.CountBridge
