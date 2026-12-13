module

public import Work2.ArithmeticOrdinatesBase

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic

@[expose] public section

/-! Positive unfolded ordinates are indexed by occurrences. This file uses no
arithmetic hypothesis or simplicity. The final bound counts ordered pairs and
does not restrict their second endpoint to the anchor interval. -/
noncomputable section
open Filter Finset Set
open scoped Topology
namespace Work2.W10

def halfGrid : Set ℝ := Set.range (fun z : ℤ => (z:ℝ)/2)
def halfDist (x : ℝ) := Metric.infDist x halfGrid

theorem halfDist_lt (x δ : ℝ) :
    halfDist x < δ ↔ ∃ z : ℤ, |x - (z:ℝ)/2| < δ := by
  rw [halfDist,halfGrid,Metric.infDist_lt_iff (Set.range_nonempty _)]
  simp [halfGrid,Real.dist_eq]

theorem halfDist_neg (x : ℝ) : halfDist (-x) = halfDist x := by
  apply eq_of_forall_gt_iff
  intro r
  rw [halfDist_lt,halfDist_lt]
  constructor <;> rintro ⟨z,hz⟩ <;> refine ⟨-z,?_⟩
  · simpa only [Int.cast_neg,neg_div,sub_neg_eq_add,← abs_neg (-x-(z:ℝ)/2),neg_sub,add_comm,sub_neg_eq_add] using hz
  · rw [Int.cast_neg,neg_div,show -x - -((z:ℝ)/2) = -(x-(z:ℝ)/2) by ring,abs_neg]; exact hz

/-- A defect in a short run forces a defect in a single adjacent gap. -/
theorem crossed_gap (Y : Ordinates) (i l K : ℕ) (hl : 0<l) (hlK : l ≤ K)
    (δ : ℝ) (hd : 0 < δ) (h : δ ≤ halfDist (Y.y (i+l)-Y.y i)) :
    ∃ r < l, δ/(K:ℝ) ≤ halfDist (Y.y (i+r+1)-Y.y (i+r)) := by
  by_contra! hn
  have hK : 0<(K:ℝ) := by exact_mod_cast (show 0<K by omega)
  have build (m : ℕ) (hm : m≤l) : ∃ z : ℤ,
      |Y.y (i+m)-Y.y i-(z:ℝ)/2| ≤ (m:ℝ)*(δ/K) ∧
      (0<m → |Y.y (i+m)-Y.y i-(z:ℝ)/2| < (m:ℝ)*(δ/K)) := by
    induction m with
    | zero => exact ⟨0,by simp,by simp⟩
    | succ m ih =>
      obtain ⟨z,hz,_⟩ := ih (by omega)
      obtain ⟨q,hq⟩ := (halfDist_lt _ _).mp (hn m (by omega))
      have he : Y.y (i+(m+1))-Y.y i-((z+q:ℤ):ℝ)/2 =
          (Y.y (i+m+1)-Y.y (i+m)-(q:ℝ)/2) + (Y.y (i+m)-Y.y i-(z:ℝ)/2) := by
        push_cast; rw [Nat.add_assoc]; ring
      have hb := (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hq hz)
      refine ⟨z+q,?_,?_⟩
      all_goals rw [he,Nat.cast_succ]
      · linarith
      · intro _; linarith
  obtain ⟨z, _, hz⟩ := build l le_rfl
  have hδ : (l:ℝ)*(δ/K) ≤ δ := by
    rw [← mul_div_assoc,div_le_iff₀ hK]
    exact mul_comm δ (K:ℝ) ▸ (mul_le_mul_of_nonneg_right (by exact_mod_cast hlK) hd.le)
  exact (not_lt.mpr h) ((halfDist_lt _ _).mpr ⟨z,(hz hl).trans_le hδ⟩)

namespace Ordinates

def neighbors (Y : Ordinates) (M : ℝ) (i : ℕ) : Finset ℕ :=
  (Y.prefixSites (Y.y i + M)).filter (fun j => i ≠ j ∧ |Y.y j-Y.y i| ≤ M)

@[simp] theorem mem_neighbors (Y : Ordinates) (M : ℝ) (i j : ℕ) :
    j ∈ Y.neighbors M i ↔ i ≠ j ∧ |Y.y j-Y.y i| ≤ M := by
  rw [neighbors,mem_filter,mem_prefix]
  exact ⟨And.right,fun h => ⟨by linarith [(abs_le.mp h.2).2],h⟩⟩

def badGaps (Y : Ordinates) (τ V : ℝ) : Finset ℕ :=
  (Y.prefixSites V).filter (fun i => τ ≤ halfDist (Y.y (i+1)-Y.y i))

def defectPartners (Y : Ordinates) (M δ : ℝ) (i : ℕ) : Finset ℕ :=
  (Y.neighbors M i).filter (fun j => δ ≤ halfDist (Y.y j-Y.y i))

def defectCount (Y : Ordinates) (M δ V : ℝ) : ℕ :=
  ∑ i ∈ Y.prefixSites V, (Y.defectPartners M δ i).card

def shortCount (Y : Ordinates) (d V : ℝ) : ℕ :=
  ∑ i ∈ Y.prefixSites V, (Y.neighbors d i).card

def pairMoment (Y : Ordinates) (M V : ℝ) : ℕ :=
  ∑ i ∈ Y.prefixSites V, (Y.neighbors M i).card^2

/-- The index separation cannot exceed the number of locally available
partners, even if some sites coincide. -/
theorem sep_le_neighbors (Y : Ordinates) {M : ℝ} {i j : ℕ} (h : j ∈ Y.neighbors M i) :
    max i j - min i j ≤ (Y.neighbors M i).card := by
  obtain ⟨hij,hd⟩ := (Y.mem_neighbors _ _ _).mp h
  rcases lt_or_gt_of_ne hij with h|h
  · rw [max_eq_right h.le,min_eq_left h.le,← Nat.card_Ioc]
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_Ioc.mp hk
    apply (Y.mem_neighbors _ _ _).mpr
    exact ⟨hk₁.ne,abs_le.mpr ⟨by linarith [Y.sorted hk₁.le,(abs_nonneg _).trans hd],
      by linarith [Y.sorted hk₂,(abs_le.mp hd).2]⟩⟩
  · rw [max_eq_left h.le,min_eq_right h.le,← Nat.card_Ico]
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_Ico.mp hk
    apply (Y.mem_neighbors _ _ _).mpr
    exact ⟨hk₂.ne',abs_le.mpr ⟨by linarith [Y.sorted hk₁,(abs_le.mp hd).1],
      by linarith [Y.sorted hk₂.le,abs_nonneg (Y.y j-Y.y i)]⟩⟩


private abbrev IndexPair := Σ _ : ℕ, ℕ

private def triangle (K : ℕ) : Finset IndexPair :=
  (Finset.range K).sigma (fun d => Finset.range (d+1))

private theorem triangle_size (K : ℕ) : 2*(triangle K).card = K*(K+1) := by
  simp only [triangle,Finset.card_sigma,Finset.card_range]
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ]; nlinarith

private def crossedPairs (K m : ℕ) : Finset IndexPair :=
  ((Finset.univ (α:=Bool)) ×ˢ triangle K).image fun ⟨b,t⟩ =>
    if b then ⟨m-t.2,m-t.2+(t.1+1)⟩ else ⟨m-t.2+(t.1+1),m-t.2⟩

private theorem crossedPairs_card (K m : ℕ) : (crossedPairs K m).card ≤ K*(K+1) := by
  apply Finset.card_image_le.trans
  simpa only [Finset.card_product,Finset.card_univ,Fintype.card_bool] using (triangle_size K).le

private def nearPairs (Y : Ordinates) (M δ V : ℝ) (K : ℕ) : Finset IndexPair :=
  (Y.prefixSites V).sigma fun i => (Y.defectPartners M δ i).filter (fun j => max i j - min i j ≤ K)

private theorem near_count (Y : Ordinates) {M δ V : ℝ} (hM : 0 ≤ M) (hd : 0 < δ) (K : ℕ) :
    (nearPairs Y M δ V K).card ≤ (Y.badGaps (δ/K) (V+M)).card*(K*(K+1)) := by
  apply (Finset.card_le_card (t:=(Y.badGaps (δ/K) (V+M)).biUnion (crossedPairs K)) ?_).trans
    (Finset.card_biUnion_le_card_mul _ _ _ (fun m _ => crossedPairs_card K m))
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp hij
  obtain ⟨hj,hK⟩ := Finset.mem_filter.mp hj
  obtain ⟨hj, hbad⟩ := Finset.mem_filter.mp hj
  obtain ⟨hne, hdij⟩ := (Y.mem_neighbors _ _ _).mp hj
  change i ≠ j at hne
  change max i j - min i j ≤ K at hK
  change δ ≤ halfDist (Y.y j - Y.y i) at hbad
  have hiV := (Y.mem_prefix _ _).mp hi
  have hjV : Y.y j ≤ V+M := by linarith [(abs_le.mp hdij).2]
  let s := min i j
  let t := max i j
  have hst : s<t := by dsimp [s,t]; omega
  change t-s ≤ K at hK
  have htt : s+(t-s) = t := by omega
  have hb : δ ≤ halfDist (Y.y (s+(t-s))-Y.y s) := by
    rw [htt]
    rcases lt_or_gt_of_ne hne with h|h
    · simpa [s,t,min_eq_left h.le,max_eq_right h.le] using hbad
    · simp only [s,t,min_eq_right h.le,max_eq_left h.le]
      rw [show Y.y i-Y.y j = -(Y.y j-Y.y i) by ring,halfDist_neg]
      exact hbad
  obtain ⟨r,hr,hrbad⟩ := crossed_gap Y s (t-s) K (by omega) hK δ hd hb
  let m := s+r
  have hm : m ∈ Y.badGaps (δ/K) (V+M) := by
    refine Finset.mem_filter.mpr ⟨(Y.mem_prefix _ _).mpr ?_, hrbad⟩
    have hle : m ≤ t := by dsimp [m]; omega
    calc Y.y m ≤ Y.y t := Y.sorted hle
         _ ≤ V+M := by rcases le_total i j with h|h <;> simp [t,max_eq_right h,max_eq_left h] <;> linarith
  apply Finset.mem_biUnion.mpr
  refine ⟨m,hm,Finset.mem_image.mpr ?_⟩
  let q : IndexPair := ⟨t-s-1,r⟩
  have hq : q ∈ triangle K :=
    Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp [q];omega),Finset.mem_range.mpr (by dsimp [q];omega)⟩
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨(true,q),Finset.mk_mem_product (Finset.mem_univ _) hq,?_⟩
    dsimp only [q,m,s,t]
    simp only [s,t,min_eq_left h.le,max_eq_right h.le] at hr
    simp [min_eq_left h.le,max_eq_right h.le]
    omega
  · refine ⟨(false,q),Finset.mk_mem_product (Finset.mem_univ _) hq,?_⟩
    dsimp only [q,m,s,t]
    simp only [s,t,min_eq_right h.le,max_eq_left h.le] at hr
    simp [min_eq_right h.le,max_eq_left h.le]
    omega

private theorem long_count (Y : Ordinates) (M δ V : ℝ) (K : ℕ) :
    K * (∑ i ∈ Y.prefixSites V, ((Y.defectPartners M δ i).filter (fun j => ¬ max i j-min i j ≤ K)).card) ≤
      Y.pairMoment M V := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let F := (Y.defectPartners M δ i).filter (fun j => ¬ max i j-min i j ≤ K)
  let C := (Y.neighbors M i).card
  change K*F.card ≤ C^2
  by_cases hF : F.Nonempty
  · obtain ⟨j,hj⟩ := hF
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hj
    have h₃ := Y.sep_le_neighbors (Finset.mem_filter.mp h₁).1
    have hC : K ≤ C := by dsimp [C];omega
    have hFC : F.card ≤ C := (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
    simpa [sq] using Nat.mul_le_mul hC hFC
  · simp [Finset.not_nonempty_iff_eq_empty.mp hF]

/-- Integer form of the manuscript's ordered gap-transfer estimate. No
first- or higher-moment estimate is an input to this deterministic inequality. -/
theorem defect_count_bound (Y : Ordinates) {M δ V : ℝ} (hM : 0 ≤ M) (hd : 0 < δ) (K : ℕ) :
    K*Y.defectCount M δ V ≤ Y.pairMoment M V + K*(K*(K+1))*(Y.badGaps (δ/K) (V+M)).card := by
  have hn := near_count Y (V:=V) hM hd K
  have hl := long_count Y M δ V K
  have hsplit : Y.defectCount M δ V = (nearPairs Y M δ V K).card +
      ∑ i ∈ Y.prefixSites V, ((Y.defectPartners M δ i).filter (fun j => ¬ max i j-min i j ≤ K)).card := by
    rw [nearPairs,Finset.card_sigma,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.card_filter_add_card_filter_not _).symm
  rw [hsplit,Nat.mul_add]
  nlinarith [Nat.mul_le_mul_left K hn]

#print axioms defect_count_bound
end Ordinates
end Work2.W10
