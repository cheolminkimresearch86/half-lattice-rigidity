module

public import Work2.W8AnchorDiagonal
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section

/-! Section 7 and Appendix A. Quantitative cell masses via labelled rectangles and Hölder. -/
noncomputable section
open MeasureTheory Set Classical
open scoped ENNReal
namespace Work2.W8
open Model

private theorem tensor_weights {L : Type*} (n : ℕ) (w : Fin n → L → ℝ≥0∞) :
    (∑' s : Fin n → L, ∏ i, w i (s i)) = ∏ i, (∑' z, w i z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => L)).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply,Fin.prod_univ_succ, Fin.cons_zero,Fin.cons_succ,
      ENNReal.tsum_mul_left,ih,ENNReal.tsum_mul_right]

theorem sampleAnchor_le_rect (C : Config) (n : ℕ) (b : Bool) {s : Set (ℝ × Coordinates n)}
    (hs : MeasurableSet s) (A : Fin (n+1) → Set ℝ)
    (hb : ∀ x : Coordinates (n+1), anchorChart x ∈ s → ∀ i, x i ∈ A i) :
    C.sampleAnchor n b s ≤ ∏ i, C.count (A i) := by
  let w (i : Fin (n+1)) (l : C.Label) := (A i).indicator (fun _ => (1:ℝ≥0∞)) l.1
  have H (l : Fin (n+1) → C.Label) :
      s.indicator 1 (anchorChart (fun i => (l i).1)) ≤ ∏ i, w i (l i) := by
    by_cases hh : anchorChart (fun i => (l i).1) ∈ s
    · simp [Set.indicator_of_mem hh,w,Set.indicator_of_mem (hb _ hh _)]
    · simp [Set.indicator_of_notMem hh]
  simp_rw [C.count_eq_labelSum]
  rw [← tensor_weights,Config.sampleAnchor_apply _ _ _ hs]
  cases b
  · exact (ENNReal.tsum_le_tsum (fun l : Fin (n+1) ↪ C.Label => H l)).trans
      (ENNReal.tsum_comp_le_tsum_of_injective DFunLike.coe_injective (fun l : Fin (n+1) → C.Label => ∏ i, w i (l i)))
  · exact ENNReal.tsum_le_tsum H

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

def UnitCellL4 (P : Measure Ω) (X : Ω → Config) : Prop :=
  ∀ x : ℝ, eLpNorm (fun ω => (X ω).realCount (Ico x (x+1))) 4 P ≤ 5

private def cellR (X : Ω → Config) (x L : ℝ) (ω : Ω) := (X ω).realCount (Ico x (x+L))

private theorem cellR_meas (hX : Measurable X) (x L : ℝ) : Measurable (cellR X x L) :=
  (Config.measurable_realCount measurableSet_Ico).comp hX

private theorem cellR_enorm (x L : ℝ) (ω : Ω) : ‖cellR X x L ω‖ₑ = (X ω).count (Ico x (x+L)) := by
  rw [cellR,Config.realCount,← ofReal_norm_eq_enorm, Real.norm_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal]
  rw [← Config.countingMeasure_apply _ measurableSet_Ico]
  exact measure_Ico_lt_top.ne

private theorem doubleCell (hX : Measurable X) (h : UnitCellL4 P X) (x : ℝ) :
    eLpNorm (cellR X x 2) 4 P ≤ 10 := by
  have he : cellR X x 2 = cellR X x 1 + cellR X (x+1) 1 := by
    funext ω
    simp only [cellR,Config.realCount,Pi.add_apply]
    simp_rw [← Config.countingMeasure_apply _ measurableSet_Ico]
    have u : Ico x (x+1) ∪ Ico (x+1) (x+1+1) = Ico x (x+2) := by
      rw [Ico_union_Ico_eq_Ico (by linarith) (by linarith),show x+1+1=x+2 by ring]
    rw [← u,measure_union (Set.disjoint_left.mpr (by rintro a ⟨_,h⟩ ⟨g,_⟩; linarith)) measurableSet_Ico,
      ENNReal.toReal_add measure_Ico_lt_top.ne measure_Ico_lt_top.ne]
  rw [he]
  exact (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans
    ((add_le_add (h x) (h (x+1))).trans (by norm_num))

theorem cellL4_two (hX : Measurable X) (h : UnitCellL4 P X) (x : ℝ) :
    eLpNorm (fun ω => (X ω).realCount (Ico x (x+2))) 4 P ≤ 10 := doubleCell hX h x

theorem cellL4_three (hX : Measurable X) (h : UnitCellL4 P X) (x : ℝ) :
    eLpNorm (fun ω => (X ω).realCount (Ico x (x+3))) 4 P ≤ 15 := by
  have he : cellR X x 3 = cellR X x 2 + cellR X (x+2) 1 := by
    funext ω
    simp only [cellR,Config.realCount,Pi.add_apply]
    simp_rw [← Config.countingMeasure_apply _ measurableSet_Ico]
    have u : Ico x (x+2) ∪ Ico (x+2) (x+2+1) = Ico x (x+3) := by
      rw [Ico_union_Ico_eq_Ico (by linarith) (by linarith),show x+2+1=x+3 by ring]
    rw [← u,measure_union (Set.disjoint_left.mpr (by rintro a ⟨_,h⟩ ⟨g,_⟩; linarith)) measurableSet_Ico,
      ENNReal.toReal_add measure_Ico_lt_top.ne measure_Ico_lt_top.ne]
  change eLpNorm (cellR X x 3) 4 P ≤ _
  rw [he]
  exact (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans
    ((add_le_add (doubleCell hX h x) (h (x+2))).trans (by norm_num))

private theorem pair_block (C : Config) (x : ℝ) (b : Bool) :
    C.sampleAnchor 1 b (Ico 0 1 ×ˢ ((fun u : Coordinates 1 => u 0) ⁻¹' Ico x (x+1))) ≤
      C.count (Ico 0 1) * C.count (Ico x (x+2)) := by
  let A : Fin 2 → Set ℝ := ![Ico 0 1,Ico x (x+2)]
  have H := sampleAnchor_le_rect C 1 b (s := Ico 0 1 ×ˢ ((fun u : Coordinates 1 => u 0) ⁻¹' Ico x (x+1))) (measurableSet_Ico.prod ((measurable_pi_apply 0) measurableSet_Ico)) A
  rw [Fin.prod_univ_two] at H
  apply H
  rintro z ⟨h0,hu⟩ i
  change z 0 ∈ Ico 0 1 at h0
  change z 1-z 0 ∈ Ico x (x+1) at hu
  fin_cases i
  · exact h0
  · change z 1 ∈ Ico x (x+2)
    exact ⟨by linarith [h0.1,hu.1],by linarith [h0.2,hu.2]⟩

theorem scalar_cell_mass [IsProbabilityMeasure P] (hX : Measurable X) (h : UnitCellL4 P X) (b : Bool) (x : ℝ) :
    ((unitSlice (tupleAnchorLaw P X 1 b)).map (fun u => u 0)) (Ico x (x+1)) ≤ 50 := by
  rw [Measure.map_apply (measurable_pi_apply 0) measurableSet_Ico,unitSlice_apply _ ((measurable_pi_apply 0) measurableSet_Ico),
    tupleAnchorLaw_apply hX _ _ (measurableSet_Ico.prod ((measurable_pi_apply 0) measurableSet_Ico))]
  refine (lintegral_mono fun ω => pair_block (X ω) x b).trans ?_
  have h0 := (cellR_meas hX 0 1).aestronglyMeasurable (μ := P)
  have h1 := (cellR_meas hX x 2).aestronglyMeasurable (μ := P)
  have e : (∫⁻ ω, (X ω).count (Ico 0 1) * (X ω).count (Ico x (x+2)) ∂P) =
      eLpNorm (cellR X 0 1 * cellR X x 2) 1 P := by
    rw [eLpNorm_one_eq_lintegral_eNorm (h0.mul h1)]
    simp [Pi.mul_apply,enorm_mul,cellR_enorm]
  rw [e]
  refine (eLpNorm_smul_le_mul_eLpNorm (p:=2) (q:=2) (r:=1) h0 h1).trans ?_
  exact (mul_le_mul' ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2:ℝ≥0∞) ≤ 4)).trans (h 0))
    ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2:ℝ≥0∞) ≤ 4)).trans (doubleCell hX h x))).trans (by norm_num)

theorem raw_cell_mass [IsProbabilityMeasure P] (hX : Measurable X) (h : UnitCellL4 P X) (x : ℝ) :
    reducedPairMeasure P X (Ico x (x+1)) ≤ 50 := by
  rw [← ordinaryReduced_eq_rawPair hX]
  exact scalar_cell_mass hX h true x

theorem factorial_pair_cell_mass [IsProbabilityMeasure P] (hX : Measurable X) (h : UnitCellL4 P X) (x : ℝ) :
    factorialPairReduced P X (Ico x (x+1)) ≤ 50 := scalar_cell_mass hX h false x

theorem triple_cell_mass [IsProbabilityMeasure P] (hX : Measurable X) (h : UnitCellL4 P X) (x y : ℝ) :
    factorialReduced P X 2 {u | u 0 ∈ Ico x (x+1) ∧ u 1 ∈ Ico y (y+1)} ≤ 500 := by
  let s : Set (Coordinates 2) := {u | u 0 ∈ Ico x (x+1) ∧ u 1 ∈ Ico y (y+1)}
  have hs : MeasurableSet s := ((measurable_pi_apply 0) measurableSet_Ico).inter ((measurable_pi_apply 1) measurableSet_Ico)
  change factorialReduced P X 2 s ≤ _
  rw [factorialReduced,unitSlice_apply _ hs,factorialAnchorLaw,tupleAnchorLaw_apply hX _ _ (measurableSet_Ico.prod hs)]
  let A : Fin 3 → Set ℝ := ![Ico 0 1,Ico x (x+2),Ico y (y+2)]
  have hb (z : Coordinates 3) (hz : anchorChart z ∈ Ico 0 1 ×ˢ s) : ∀ i, z i ∈ A i := by
    change z 0 ∈ Ico 0 1 ∧ z 1-z 0 ∈ Ico x (x+1) ∧ z 2-z 0 ∈ Ico y (y+1) at hz
    intro i
    fin_cases i
    · exact hz.1
    · change z 1 ∈ Ico x (x+2)
      exact ⟨by linarith [hz.1.1,hz.2.1.1],by linarith [hz.1.2,hz.2.1.2]⟩
    · change z 2 ∈ Ico y (y+2)
      exact ⟨by linarith [hz.1.1,hz.2.2.1],by linarith [hz.1.2,hz.2.2.2]⟩
  refine (lintegral_mono fun ω => sampleAnchor_le_rect (X ω) _ false (measurableSet_Ico.prod hs) A hb).trans ?_
  change (∫⁻ ω, ∏ i : Fin 3, (X ω).count (A i) ∂P) ≤ _
  simp only [Fin.prod_univ_three]
  let f := cellR X 0 1
  let g := cellR X x 2
  let k := cellR X y 2
  have hf := (cellR_meas hX 0 1).aestronglyMeasurable (μ := P)
  have hg := (cellR_meas hX x 2).aestronglyMeasurable (μ := P)
  have hk := (cellR_meas hX y 2).aestronglyMeasurable (μ := P)
  have e : (∫⁻ ω, (X ω).count (A 0)*(X ω).count (A 1)*(X ω).count (A 2) ∂P) = eLpNorm (f * g * k) 1 P := by
    rw [eLpNorm_one_eq_lintegral_eNorm ((hf.mul hg).mul hk)]
    simp [A, f, g, k, Pi.mul_apply,enorm_mul,cellR_enorm]
  rw [e]
  have Hk := (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2:ℝ≥0∞) ≤ 4)).trans (doubleCell hX h y)
  haveI : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  have Hfg : eLpNorm (f*g) 2 P ≤ 50 :=
    (eLpNorm_smul_le_mul_eLpNorm (p:=4) (q:=4) (r:=2) hf hg).trans ((mul_le_mul' (h 0) (doubleCell hX h x)).trans (by norm_num))
  exact (eLpNorm_smul_le_mul_eLpNorm (p:=2) (q:=2) (r:=1) (hf.mul hg) hk).trans
    ((mul_le_mul' Hfg Hk).trans (by norm_num))

#print axioms factorial_pair_cell_mass
#print axioms raw_cell_mass
#print axioms triple_cell_mass
end Work2.W8
