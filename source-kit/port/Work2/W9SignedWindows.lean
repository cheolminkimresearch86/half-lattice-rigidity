module

public import Work2.ArithmeticOrdinatesBase
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Signed occurrence windows and the endpoint count estimate for the
unrestricted one-point translated-correlation bridge. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Finset Set
open scoped Topology
namespace Work2.W10.Ordinates

abbrev SignedLabel := Bool × ℕ
def signed (Y : Ordinates) (p : SignedLabel) : ℝ := if p.1 then Y.y p.2 else -Y.y p.2
@[simp] theorem abs_signed (Y : Ordinates) (p : SignedLabel) : |Y.signed p| = Y.y p.2 := by
  cases p with | mk b i => cases b <;> simp [signed,abs_of_pos (Y.positive i)]

def signedClosed (Y : Ordinates) (a b : ℝ) : Finset SignedLabel :=
  ((Finset.univ (α:=Bool)) ×ˢ Y.prefixSites (max |a| |b|)).filter
    (fun p => a≤Y.signed p ∧ Y.signed p≤b)

@[simp] theorem mem_signedClosed (Y : Ordinates) (a b : ℝ) (p : SignedLabel) :
    p∈Y.signedClosed a b ↔ a≤Y.signed p ∧ Y.signed p≤b := by
  simp only [signedClosed,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,true_and,mem_prefix]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rw [← Y.abs_signed p,abs_le]
  constructor <;> linarith [le_max_left |a| |b|,le_max_right |a| |b|,neg_le_abs a,le_abs_self b,h.1,h.2]

def signedWindow (Y : Ordinates) (a b : ℝ) := (Y.signedClosed a b).filter (fun p => a<Y.signed p)

@[simp] theorem mem_signedWindow (Y : Ordinates) (a b : ℝ) (p : SignedLabel) :
    p∈Y.signedWindow a b ↔ a<Y.signed p ∧ Y.signed p≤b := by
  simp only [signedWindow,Finset.mem_filter,mem_signedClosed];exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.le,h.2⟩,h.1⟩⟩

theorem window_origin (Y : Ordinates) (V : ℝ) :
    (Y.signedWindow 0 V).card=(Y.prefixSites V).card := by
  have he : Y.signedWindow 0 V = {true} ×ˢ Y.prefixSites V := by
    ext ⟨b,i⟩
    cases b <;> simp [signed,Y.positive i,(Y.positive i).le]
  simp [he]

def SignedCellGrowth (Y : Ordinates) := ∃ C : ℝ, 0≤C ∧ ∀ u : ℝ,
  ((Y.signedClosed u (u+1)).card:ℝ) ≤ C*(1+Real.log (2+|u|))

theorem cellCover (Y : Ordinates) (a b r : ℝ) (h : b-a≤r) :
    Y.signedClosed a b ⊆ (Finset.range (⌈r⌉₊+1)).biUnion
        (fun k : ℕ => Y.signedClosed (a+k) (a+k+1)) := by
  intro p hp
  obtain ⟨ha,hb⟩ := (Y.mem_signedClosed _ _ _).mp hp
  let k := ⌊Y.signed p-a⌋₊
  have hn : 0≤Y.signed p-a := sub_nonneg.mpr ha
  refine Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ?_),
    (Y.mem_signedClosed _ _ _).mpr ⟨?_,?_⟩⟩
  · apply Nat.floor_le_of_le
    linarith [Nat.le_ceil r]
  · linarith [Nat.floor_le hn]
  · linarith [Nat.lt_floor_add_one (Y.signed p-a)]

theorem endpoint_cell_count (Y : Ordinates) (C : ℝ) (hC : 0≤C)
    (hg : ∀ u : ℝ, ((Y.signedClosed u (u+1)).card:ℝ) ≤ C*(1+Real.log (2+|u|)))
    {a b V r : ℝ} (hV : 0≤V) (hr : 0≤r) (h : b-a≤r) (ha : |a|≤V+r) :
    ((Y.signedClosed a b).card:ℝ) ≤ 8*C*(1+r)^2*(1+Real.log (2+V)) := by
  let S := Finset.range (⌈r⌉₊+1)
  let L := 1+Real.log (2+V)
  have hL : 1≤L := by dsimp [L];linarith [Real.log_nonneg (by linarith : 1≤2+V)]
  have hS : (S.card:ℝ) ≤ r+2 := by simp only [S,Finset.card_range,Nat.cast_add_one]; linarith [Nat.ceil_lt_add_one hr]
  have hh (k : ℕ) (hk : k∈S) : C*(1+Real.log (2+|a+k|)) ≤ C*(L+(2*r+2)) := by
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hk'' : (k:ℝ)<r+1 := (Nat.cast_le.mpr hk').trans_lt (Nat.ceil_lt_add_one hr)
    have hu : |a+k|≤V+2*r+1 := by
      have hh := abs_add_le a (k:ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)] at hh
      linarith
    have hlog := Real.log_le_log (by positivity : 0<2+|a+k|)
      (show 2+|a+k|≤(2+V)*(3+2*r) by nlinarith [mul_nonneg hV hr])
    rw [Real.log_mul (by positivity) (by positivity)] at hlog
    have hlg := Real.log_le_sub_one_of_pos (by positivity : 0<3+2*r)
    exact mul_le_mul_of_nonneg_left (by dsimp [L];linarith) hC
  have hnat := (Finset.card_le_card (Y.cellCover a b r h)).trans Finset.card_biUnion_le
  have hreal := Nat.cast_le (α:=ℝ).mpr hnat
  push_cast at hreal
  apply hreal.trans
  calc
    _ ≤ ∑ _k ∈ S,C*(L+(2*r+2)) := Finset.sum_le_sum (fun k hk => (hg _).trans (hh k hk))
    _ = (S.card:ℝ)*(C*(L+(2*r+2))) := by simp
    _ ≤ (r+2)*(C*(L+(2*r+2))) := mul_le_mul_of_nonneg_right hS (by positivity)
    _ ≤ _ := by
      change _ ≤ 8*C*(1+r)^2*L
      have h1 : r+2≤2*(1+r) := by linarith
      have h2 : L+(2*r+2)≤4*(1+r)*L := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hL)]
      calc _ ≤ 2*(1+r)*(C*(4*(1+r)*L)) := by gcongr
           _ = _ := by ring

theorem window_difference (Y : Ordinates) (hg : Y.SignedCellGrowth) :
    ∃ A : ℝ, 0≤A ∧ ∀ V : ℝ, 0≤V → ∀ x : ℝ,
      |((Y.signedWindow x (V+x)).card:ℝ) - (Y.prefixSites V).card| ≤
      A*(1+|x|)^2*(1+Real.log (2+V)) := by
  classical
  obtain ⟨C,hC,hg⟩ := hg
  refine ⟨16*C,by positivity,?_⟩
  intro V hV x
  let a := min 0 x
  let b := max 0 x
  let L := Y.signedClosed a b
  let R := Y.signedClosed (V+a) (V+b)
  let S := Y.signedWindow x (V+x)
  let T := Y.signedWindow 0 V
  have hab : b-a = |x| := by rcases le_total 0 x with h|h <;> simp [a,b,h,abs_of_nonneg,abs_of_nonpos]
  have ha : |a|≤|x| := by rcases le_total 0 x with h|h <;> simp [a,h,abs_of_nonneg,abs_of_nonpos]
  have hl := Y.endpoint_cell_count C hC hg hV (abs_nonneg x) hab.le (by linarith : |a|≤V+|x|)
  have hr := Y.endpoint_cell_count C hC hg hV (abs_nonneg x) (show (V+b)-(V+a)≤|x| by linarith)
    (show |V+a|≤V+|x| by have e := abs_add_le V a;rw [abs_of_nonneg hV] at e; linarith)
  have hST : S⊆T∪(L∪R) := by
    intro p hp
    obtain ⟨hx,hVx⟩ := (Y.mem_signedWindow _ _ _).mp hp
    by_cases hp0 : 0<Y.signed p
    · by_cases hpV : Y.signed p≤V
      · exact Finset.mem_union_left _ ((Y.mem_signedWindow _ _ _).mpr ⟨hp0,hpV⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ ((Y.mem_signedClosed _ _ _).mpr
          ⟨by dsimp [a];linarith [min_le_left 0 x],by dsimp [b];linarith [le_max_right 0 x]⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ ((Y.mem_signedClosed _ _ _).mpr
        ⟨(min_le_right 0 x).trans hx.le,(le_of_not_gt hp0).trans (le_max_left _ _)⟩))
  have hTS : T⊆S∪(L∪R) := by
    intro p hp
    obtain ⟨h0,hVp⟩ := (Y.mem_signedWindow _ _ _).mp hp
    by_cases hpx : x<Y.signed p
    · by_cases hpV : Y.signed p≤V+x
      · exact Finset.mem_union_left _ ((Y.mem_signedWindow _ _ _).mpr ⟨hpx,hpV⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ ((Y.mem_signedClosed _ _ _).mpr
          ⟨by dsimp [a];linarith [min_le_right 0 x],by dsimp [b];linarith [le_max_left 0 x]⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ ((Y.mem_signedClosed _ _ _).mpr
        ⟨(min_le_left 0 x).trans h0.le,(le_of_not_gt hpx).trans (le_max_right _ _)⟩))
  have card {U W : Finset SignedLabel} (h : U⊆W∪(L∪R)) :
      (U.card:ℝ)≤ W.card+(L.card+R.card) := by
    exact_mod_cast ((Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _)))
  rw [← Y.window_origin V]
  change |(S.card:ℝ) - T.card| ≤ _
  change (L.card:ℝ) ≤ _ at hl
  change (R.card:ℝ) ≤ _ at hr
  exact abs_le.mpr ⟨by linarith [card hTS],by linarith [card hST]⟩

#print axioms window_difference
end Work2.W10.Ordinates
