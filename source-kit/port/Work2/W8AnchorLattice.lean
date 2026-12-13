module

public import Work2.W8AnchorDiagonal
public import Work2.FactorialStatistics
public import Work2.UnitEvent

@[expose] public section

/-! Reciprocal spacing does not require an independent phase. Use a
single spacing-wide strip, then Lebesgue scaling in the anchor coordinate. -/
noncomputable section
open Set MeasureTheory Classical
open scoped ENNReal
namespace Work2.Model

namespace Config
def OnGrid (C : Config) (a θ : ℝ) : Prop :=
  ∀ x, C.mult x ≠ 0 → ∃ j : ℤ, x = θ + a*j

def gridOccupation (a : ℝ) (C : Config) (j : ℤ) : ℕ :=
  ⌊C.realCount (Ico (a*j) (a*j+a))⌋₊

theorem measurable_gridOccupation (a : ℝ) : Measurable (gridOccupation a) :=
  Measurable.of_eval fun _ => (measurable_realCount measurableSet_Ico).nat_floor

theorem site_mem_gridCell_iff {a θ : ℝ} (ha : 0<a) (hθ : θ ∈ Ico 0 a) (i j : ℤ) :
    θ+a*i ∈ Ico (a*j) (a*j+a) ↔ i=j := by
  constructor
  · rintro ⟨hl,hr⟩
    rcases lt_trichotomy i j with h|h|h
    · have e : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
      linarith [mul_le_mul_of_nonneg_left e ha.le,hθ.2]
    · exact h
    · have e : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
      linarith [mul_le_mul_of_nonneg_left e ha.le,hθ.1]
  · rintro rfl
    constructor <;> linarith [hθ.1,hθ.2]

theorem gridOccupation_eq_mult (C : Config) {a θ : ℝ} (ha : 0<a) (hθ : θ ∈ Ico 0 a)
    (hs : C.OnGrid a θ) (j : ℤ) : gridOccupation a C j = C.mult (θ+a*j) := by
  have hh : C.count (Ico (a*j) (a*j+a)) = (C.mult (θ+a*j) : ℝ≥0∞) := by
    unfold count
    rw [tsum_eq_single (θ+a*j)]
    · simp [(site_mem_gridCell_iff ha hθ j j).2 rfl]
    · intro x hx
      by_cases h : C.mult x = 0
      · simp [h]
      · obtain ⟨i,rfl⟩ := hs x h
        have hij : i ≠ j := fun he => by subst j; exact hx rfl
        simp [(site_mem_gridCell_iff ha hθ i j).not.2 hij]
  simp [gridOccupation, realCount, hh]

private def gridLabelsEquiv (C : Config) {a θ : ℝ} (ha : 0<a) (hθ : θ ∈ Ico 0 a)
    (hs : C.OnGrid a θ) : GridLabels (gridOccupation a C) ≃ C.Label := by
  let toL : GridLabels (gridOccupation a C) → C.Label := fun l =>
    ⟨θ+a*l.1,Fin.cast (gridOccupation_eq_mult C ha hθ hs _) l.2⟩
  apply Equiv.ofBijective toL
  constructor
  · rintro ⟨j,u⟩ ⟨k,v⟩ h
    have e : θ+a*j = θ+a*k := congrArg Sigma.fst h
    have jk : j=k := by
      exact_mod_cast (mul_left_cancel₀ ha.ne' (add_left_cancel e))
    subst k
    exact congrArg (Sigma.mk j) (Fin.ext (congrArg (fun z : C.Label => z.2.val) h))
  · rintro ⟨x,u⟩
    obtain ⟨j,rfl⟩ := hs x (by have := u.isLt; omega)
    exact ⟨⟨j, Fin.cast (gridOccupation_eq_mult C ha hθ hs _).symm u⟩,by simp [toL]⟩

theorem sampleAnchor_grid_atom (C : Config) {a θ : ℝ} (ha : 0<a) (hθ : θ ∈ Ico 0 a)
    (hs : C.OnGrid a θ) {n : ℕ} (j : Fin n → ℤ) :
    C.sampleAnchor n false (Ico 0 a ×ˢ {fun i => a * (j i : ℝ)}) =
      (patternMultiplicity (gridOccupation a C) (Fin.cons 0 j) : ℝ≥0∞) := by
  classical
  let N := gridOccupation a C
  let S : Fin (n+1) → ℤ := Fin.cons (0:ℤ) j
  let T := {l : Fin (n+1) ↪ GridLabels N | SitePattern N l = S}
  let e := (Equiv.refl (Fin (n+1))).embeddingCongr (gridLabelsEquiv C ha hθ hs)
  rw [sampleAnchor_apply _ _ _ (measurableSet_Ico.prod (measurableSet_singleton _))]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← e.tsum_eq]
  have hmem (l : Fin (n+1) ↪ GridLabels N) :
      anchorChart (fun i => (e l i).1) ∈ Ico 0 a ×ˢ {fun i => a * (j i : ℝ)} ↔ l ∈ T := by
    change (θ+a*(l 0).1 ∈ Ico 0 a ∧ (fun i : Fin n => (θ+a*(l i.succ).1)-(θ+a*(l 0).1)) = _) ↔ _
    have z : θ+a*(l 0).1 ∈ Ico 0 a ↔ (l 0).1 = 0 := by simpa using! site_mem_gridCell_iff ha hθ (l 0).1 0
    rw [z]
    constructor
    · rintro ⟨hz,hu⟩
      change SitePattern N l = S
      funext k
      refine Fin.cases (motive := fun k => (l k).1 = S k) hz (fun i => ?_) k
      have h := congrFun hu i
      simp [hz] at h
      exact h.resolve_right ha.ne'
    · intro h
      change SitePattern N l = S at h
      have hz : (l 0).1 = 0 := congrFun h 0
      refine ⟨hz,funext fun i => ?_⟩
      have hi : (l i.succ).1 = j i := congrFun h i.succ
      simp [hz,hi]
  calc
    _ = ∑' l, T.indicator (fun _ => (1:ℝ≥0∞)) l := by
      apply tsum_congr
      intro l
      by_cases h : l ∈ T
      · simp [Set.indicator_of_mem h,Set.indicator_of_mem ((hmem l).2 h)]
      · simp [Set.indicator_of_notMem h,Set.indicator_of_notMem ((hmem l).not.2 h)]
    _ = ∑' _ : T, (1:ℝ≥0∞) := (tsum_subtype T (fun _ => (1:ℝ≥0∞))).symm
    _ = _ := by
      letI : Finite T := Finite.of_equiv _ (patternEquiv N S).symm
      letI : Fintype T := Fintype.ofFinite T
      simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
      rw [← Nat.card_eq_fintype_card]
      exact congrArg (fun r : ℕ => (r:ℝ≥0∞)) (pattern_card N S)
end Config

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem factorialReduced_grid_atom (hX : Measurable X) (hst : Stationary P X) {a : ℝ} (ha : 0<a)
    (hl : ∀ᵐ ω ∂P, ∃ θ ∈ Ico 0 a, (X ω).OnGrid a θ) {n : ℕ} (hm : LocalMoment P X (n+1))
    (j : Fin n → ℤ) :
    ENNReal.ofReal a * factorialReduced P X n {fun i => a*(j i : ℝ)} =
      ∫⁻ ω, (patternMultiplicity (Config.gridOccupation a (X ω)) (Fin.cons 0 j) : ℝ≥0∞) ∂P := by
  let s : Set (Coordinates n) := {fun i => a*(j i : ℝ)}
  letI := tupleAnchorLaw_finiteOnCompacts hX n false hm
  letI : IsFiniteMeasureOnCompacts (factorialReduced P X n) := finiteOnCompacts_unitSlice _
  have hv := congrArg (fun μ : Measure (ℝ × Coordinates n) => μ (Ico 0 a ×ˢ s)) (factorialAnchorLaw_eq_prod hX hst n hm)
  change factorialAnchorLaw P X n (Ico 0 a ×ˢ s) = (volume.prod (factorialReduced P X n)) (Ico 0 a ×ˢ s) at hv
  rw [Measure.prod_prod, Real.volume_Ico, sub_zero] at hv
  rw [← hv, factorialAnchorLaw, tupleAnchorLaw_apply hX _ _ (measurableSet_Ico.prod (measurableSet_singleton _))]
  apply lintegral_congr_ae
  filter_upwards [hl] with ω hh
  obtain ⟨θ,hθ,hg⟩ := hh
  exact Config.sampleAnchor_grid_atom _ ha hθ hg _

theorem factorialReduced_unitGrid_atom (hX : Measurable X) (hst : Stationary P X)
    (hl : ∀ᵐ ω ∂P, (X ω).UnitSupported) {n : ℕ} (hm : LocalMoment P X (n+1)) (j : Fin n → ℤ) :
    factorialReduced P X n {fun i => (j i : ℝ)} =
      ∫⁻ ω, (patternMultiplicity (Config.gridOccupation 1 (X ω)) (Fin.cons 0 j) : ℝ≥0∞) ∂P := by
  have h : ∀ᵐ ω ∂P, ∃ θ ∈ Ico 0 1, (X ω).OnGrid 1 θ := by
    filter_upwards [hl] with ω hh
    obtain ⟨u,hu⟩ := hh
    refine ⟨Int.fract u, ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
    intro x hx
    obtain ⟨k,rfl⟩ := hu x hx
    refine ⟨⌊u⌋+k,?_⟩
    push_cast
    linarith [Int.fract_add_floor u]
  simpa using! factorialReduced_grid_atom hX hst (show 0<(1:ℝ) by norm_num) h hm j

theorem factorialReduced_halfGrid_atom (hX : Measurable X) (hst : Stationary P X)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) {n : ℕ} (hm : LocalMoment P X (n+1)) (j : Fin n → ℤ) :
    factorialReduced P X n {fun i => (j i : ℝ)/2} =
      2 * ∫⁻ ω, (patternMultiplicity (X ω).occupation (Fin.cons 0 j) : ℝ≥0∞) ∂P := by
  have h : ∀ᵐ ω ∂P, ∃ θ ∈ Ico 0 (1/2:ℝ), (X ω).OnGrid (1/2) θ := by
    filter_upwards [hl] with ω hh
    obtain ⟨θ,hθ,hs⟩ := hh
    exact ⟨θ,hθ,by simpa [Config.OnGrid, Config.OnHalfLattice,div_eq_mul_inv,mul_comm] using! hs⟩
  have he := factorialReduced_grid_atom hX hst (show (0:ℝ)<1/2 by norm_num) h hm j
  have eq (C : Config) : Config.gridOccupation (1/2) C = C.occupation := by
    funext i
    simp [Config.gridOccupation,Config.occupation,Config.halfCell,div_eq_mul_inv,mul_comm]
  simp_rw [eq] at he
  rw [← he, ← mul_assoc]
  norm_num [ENNReal.ofReal_div_of_pos,div_eq_mul_inv,mul_comm]
  rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

#print axioms factorialReduced_unitGrid_atom
#print axioms factorialReduced_halfGrid_atom
#print axioms factorialReduced_grid_atom
end Work2.Model
