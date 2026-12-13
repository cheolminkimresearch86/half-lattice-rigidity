module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Work2.RiemannCountReduction
public import Work2.W9SignedWindows

@[expose] public section

/-! Bounds for translated signed unit cells deduced from the printed
effective counting estimate, retaining both endpoints and zero labels. -/
noncomputable section
open Set Filter Finset
open scoped Topology
namespace Work2.Arithmetic
open W10
private theorem height_for {A V : ℝ} (hV : phi A≤V) : ∃ T : ℝ, A≤T ∧ phi T=V := by
  obtain ⟨B,hB,hAB⟩ := ((phi_infty.eventually_ge_atTop V).and (eventually_ge_atTop A)).exists
  obtain ⟨T,hT,e⟩ := intermediate_value_Icc hAB (f:=phi) (Real.continuous_mul_log.div_const _).continuousOn ⟨hV,hB⟩
  exact ⟨T,hT.1,e⟩

private theorem count_remainder (hc : PrintedZeroCount) {T : ℝ} (h : Real.exp 1≤T) :
    |countedAtHeight T-(phi T-T*(Real.log (2*Real.pi*Real.exp 1)/(2*Real.pi)))|≤9+Real.log T := by
  have ht : 0<T := lt_of_lt_of_le (Real.exp_pos _) h
  have hl : 1≤Real.log T := by simpa using Real.log_le_log (Real.exp_pos 1) h
  have e := hc T h
  rw [Real.log_div ht.ne' (by positivity),show T/(2*Real.pi)*(Real.log T-Real.log (2*Real.pi*Real.exp 1)) =
    phi T-T*(Real.log (2*Real.pi*Real.exp 1)/(2*Real.pi)) by unfold phi;ring] at e
  exact e.trans (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0<Real.log T)])

theorem prefix_difference (hc : PrintedZeroCount) {S T : ℝ} (hs : Real.exp 1 ≤ S) (ht : S≤T) :
    (Fintype.card (BaseLabel (phi T)):ℝ)-(Fintype.card (BaseLabel (phi S)):ℝ) ≤
      phi T-phi S+18+2*Real.log T := by
  have h1 := count_remainder hc hs
  have h2 := count_remainder hc (hs.trans ht)
  have hp : 0<S := (Real.exp_pos _).trans_le hs
  have hl := Real.log_le_log hp ht
  have hlS : lowPrefix S = Finset.univ := by
    apply Finset.filter_true_of_mem;intro i _;exact i.1.property.2.1.trans ((Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans hs)
  have hlT : lowPrefix T = Finset.univ := by
    apply Finset.filter_true_of_mem;intro i _;exact i.1.property.2.1.trans (((Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans hs).trans ht)
  have hz : 0≤Real.log (2*Real.pi*Real.exp 1)/(2*Real.pi) := by
    apply div_nonneg _ (by positivity)
    apply Real.log_nonneg
    nlinarith [Real.one_le_exp (by norm_num : (0:ℝ)≤1),Real.pi_gt_three,Real.exp_pos 1]
  have hm := mul_le_mul_of_nonneg_right ht hz
  have ha := (abs_le.mp h1).1
  have hb := (abs_le.mp h2).2
  unfold countedAtHeight at ha hb
  rw [hlS] at ha;rw [hlT] at hb
  linarith

theorem signedCellGrowth_of_printed (hc : PrintedZeroCount) :
    (ordinates (normalizedCounting_of_printed hc)).SignedCellGrowth := by
  let h := normalizedCounting_of_printed hc
  let Y := ordinates h
  let B := |phi (Real.exp 1)|+3
  let small := 2*(Y.prefixSites (B+1)).card
  let C := (small:ℝ)+100+4*|Real.log (2*Real.pi)|
  have hC : 0≤C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro u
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
    have hb : (small:ℝ)≤C := by dsimp [C];linarith [abs_nonneg (Real.log (2*Real.pi))]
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
    have ha := prefix_difference hc hs ht
    rw [hS,hT,←he,←he] at ha
    have hb : (Y.signedClosed u (u+1)).card + 2*L.card ≤ 2*U.card := by omega
    have hbr : ((Y.signedClosed u (u+1)).card:ℝ)+2*(L.card:ℝ)≤2*(U.card:ℝ) := by exact_mod_cast hb
    change (U.card:ℝ)-(L.card:ℝ) ≤ _ at ha
    have htlog : 1≤Real.log T := by simpa using Real.log_le_log (Real.exp_pos 1) (hs.trans ht)
    have htpos : 0<T := (Real.exp_pos _).trans_le (hs.trans ht)
    have htup : T ≤ (2*Real.pi)*(2+|u|) := by
      unfold phi at hT;rw [div_eq_iff (by positivity)] at hT
      nlinarith [mul_le_mul_of_nonneg_left htlog htpos.le,Real.pi_pos]
    have hlog := Real.log_le_log htpos htup
    rw [Real.log_mul (by positivity) (by positivity)] at hlog
    have hs0 : 0≤(small:ℝ) := Nat.cast_nonneg _
    have hfinal : 50+4*|Real.log (2*Real.pi)|≤C := by dsimp [C];linarith
    have hz := mul_le_mul_of_nonneg_right hfinal (show 0≤1+Real.log (2+|u|) by linarith)
    nlinarith only [ha,hbr,hlog,le_abs_self (Real.log (2*Real.pi)),hz,hw,
      mul_nonneg (abs_nonneg (Real.log (2*Real.pi))) hw]
theorem counted_ten_bound (hc : PrintedZeroCount) : countedAtHeight 10≤200 := by
  have ht : Real.exp 1≤10 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hp : 1≤2*Real.pi := by linarith [Real.pi_gt_three]
  have he : 1≤Real.exp 1 := Real.one_le_exp (by norm_num)
  have hE : 1≤2*Real.pi*Real.exp 1 := one_le_mul_of_one_le_of_one_le hp he
  have hl : 1≤Real.log 10 := by simpa using Real.log_le_log (Real.exp_pos _) ht
  have hl' := Real.log_le_sub_one_of_pos (by norm_num : 0<(10:ℝ))
  have hll := Real.log_le_sub_one_of_pos (by linarith : 0<Real.log 10)
  have hq : 10/(2*Real.pi*Real.exp 1)≤10 := div_le_self (by norm_num) hE
  have hq' : Real.log (10/(2*Real.pi*Real.exp 1))≤10 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hb := mul_le_mul_of_nonneg_left hq' (by positivity : 0≤10/(2*Real.pi))
  have h' := (abs_le.mp (hc 10 ht)).2
  linarith [div_le_self (by norm_num : (0:ℝ)≤10) hp]

end Work2.Arithmetic
