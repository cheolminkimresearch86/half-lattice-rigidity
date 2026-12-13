module

public import Work2.W9SharpLimit
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Uniform Appendix B.2 error with the manuscript's quadratic M dependence. -/
noncomputable section
open Set Finset MeasureTheory
namespace Work2.Arithmetic
open Work2.W10

private theorem strip_bound (Y : Ordinates) {C V M a b : ℝ} (hC : 0≤C)
    (hg : ∀ u : ℝ, ((Y.signedClosed u (u+1)).card:ℝ) ≤ C*(1+Real.log (2+|u|)))
    (hV : 0≤V) (hM : 0≤M) (ha : 0≤a) (haV : a≤V) (hab : b-a≤M) :
    ((Y.signedClosed a b).card:ℝ) ≤ 8*C*(1+M)*Real.log (2+V+M) := by
  let S := Finset.range (⌈M⌉₊+1)
  let L := Real.log (2+V+M)
  have hL := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2≤2+V+M)
  have hpos : 0<L := by dsimp [L]; linarith [Real.log_two_gt_d9]
  have hcard : (S.card:ℝ) ≤ 2*(1+M) := by
    simp only [S,Finset.card_range,Nat.cast_add_one]
    linarith [Nat.ceil_lt_add_one hM]
  have hnat := (Finset.card_le_card (Y.cellCover a b M hab)).trans Finset.card_biUnion_le
  have hreal := Nat.cast_le (α:=ℝ).mpr hnat
  push_cast at hreal
  apply hreal.trans
  calc
    _ ≤ ∑ _k ∈ S,4*C*L := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : (k:ℝ)<M+1 := (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).trans_lt (Nat.ceil_lt_add_one hM)
      apply (hg _).trans
      have hl := Real.log_le_log (by positivity : 0<2+|a+k|) (show 2+|a+k|≤2*(2+V+M) by
        rw [abs_of_nonneg (by positivity : 0≤a+k)]; linarith)
      rw [Real.log_mul (by norm_num) (by positivity)] at hl
      change _ ≤ 4*C*Real.log (2+V+M)
      have h : 1+Real.log (2+|a+k|)≤4*Real.log (2+V+M) := by linarith [Real.log_two_gt_d9]
      nlinarith [mul_le_mul_of_nonneg_left h hC]
    _ = (S.card:ℝ)*(4*C*L) := by simp
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hcard (show 0≤4*C*L by positivity)]

theorem uniform_sharp_endpoint (h : normalizedCounting) {C M V : ℝ} (hC : 0≤C)
    (hg : ∀ u : ℝ, (((ordinates h).signedClosed u (u+1)).card:ℝ) ≤ C*(1+Real.log (2+|u|)))
    (hM : 0≤M) (hV : 2*M<V) (s : Set ℝ) (hs : MeasurableSet s) (hgap : ∀ x∈s,|x|≤M) :
    |periodicIntensity V s-((ordinates h).trueCount V M s:ℝ)/V| ≤
      (192*C^2)*(1+M)^2*Real.log (2+V+M)^2/V := by
  let Y := ordinates h
  let B := 8*C*(1+M)*Real.log (2+V+M)
  have hv : 0<V := by linarith
  have h1 : ((Y.signedClosed (V-M) V).card:ℝ) ≤ B := strip_bound Y hC hg hv.le hM (by linarith) (by linarith) (by linarith)
  have h2 : ((Y.signedClosed 0 M).card:ℝ) ≤ B := strip_bound Y hC hg hv.le hM (by norm_num) hv.le (by linarith)
  have h3 : ((Y.signedClosed V (V+M)).card:ℝ) ≤ B := strip_bound Y hC hg hv.le hM hv.le le_rfl (by linarith)
  have hB : 0≤B := (Nat.cast_nonneg _).trans h3
  rw [periodicIntensity,dif_pos hv,periodic_reduced_eq h V M s hs hM hV hgap,← sub_div,abs_div,abs_of_pos hv]
  apply div_le_div_of_nonneg_right _ hv.le
  apply (Y.finite_endpoint M V s hM hV hgap).trans
  calc _ ≤ B*(2*B+B) := by gcongr
       _ = _ := by dsimp [B]; ring
#print axioms uniform_sharp_endpoint
end Work2.Arithmetic
