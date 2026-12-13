module

public import Mathlib.Algebra.Order.Interval.Set.Group

public import Work2.W8PositiveProcess
public import Work2.PairPatterns

@[expose] public section

/-! Uniform masses of unit difference cells and absolute integration of
summable cell envelopes for stationary processes of finite local second moment. -/
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology
namespace Work2.W8
open Model

def HasCellEnvelope (f : ℝ → ℂ) : Prop :=
  ∃ W : ℤ → ℝ, Summable W ∧ (∀ j, 0 ≤ W j) ∧
    ∀ j : ℤ, ∀ x ∈ Ico (j:ℝ) (j+1), ‖f x‖ ≤ W j

theorem schwartz_cellEnvelope (f : SchwartzMap ℝ ℂ) : HasCellEnvelope f := by
  let K : Compacts ℝ := ⟨Icc (0:ℝ) 1,isCompact_Icc⟩
  let fc : C(ℝ,ℂ) := ⟨f,f.continuous⟩
  let W (i : ℤ) := ‖(fc.comp (ContinuousMap.addRight (i:ℝ))).restrict K‖
  refine ⟨W,?_, fun _ => norm_nonneg _,?_⟩
  · apply summable_of_isBigO (Real.summable_abs_int_rpow (b:=2) (by norm_num))
    apply (isBigO_norm_restrict_cocompact fc (b:=2) (by norm_num) ?_ K).comp_tendsto Int.tendsto_coe_cofinite
    simpa [Real.norm_eq_abs] using! f.isBigO_cocompact_rpow (-2)
  · intro j x hx
    have hy : x-(j:ℝ) ∈ K := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have h := ContinuousMap.norm_coe_le_norm ((fc.comp (ContinuousMap.addRight (j:ℝ))).restrict K) ⟨x-j,hy⟩
    change ‖f (x-j+j)‖ ≤ W j at h
    simpa using! h

theorem integrable_of_unitCells {μ : Measure ℝ} {f : ℝ → ℂ} (hf : Measurable f)
    (he : HasCellEnvelope f) {M : ℝ≥0∞} (hM : M<∞)
    (hc : ∀ j : ℤ, μ (Ico (j:ℝ) (j+1)) ≤ M) : Integrable f μ := by
  obtain ⟨W,hW,h0,hb⟩ := he
  refine ⟨hf.aestronglyMeasurable,?_⟩
  change (∫⁻ x, ‖f x‖ₑ ∂μ) < ∞
  have hdecomp := lintegral_iUnion (μ:=μ) (fun _ => measurableSet_Ico)
    (pairwise_disjoint_Ico_intCast ℝ) (fun x => ‖f x‖ₑ)
  rw [iUnion_Ico_intCast, Measure.restrict_univ] at hdecomp
  rw [hdecomp]
  calc
    _ ≤ ∑' j : ℤ, ENNReal.ofReal (W j)*M := by
      apply ENNReal.tsum_le_tsum
      intro j
      calc
        _ ≤ ∫⁻ _ in Ico (j:ℝ) (j+1), ENNReal.ofReal (W j) ∂μ := by
          apply setLIntegral_mono' measurableSet_Ico
          intro x hx
          rw [←ofReal_norm_eq_enorm]
          exact ENNReal.ofReal_le_ofReal (hb j x hx)
        _ ≤ _ := by rw [setLIntegral_const]; exact mul_le_mul_right (hc _) _
    _ < ∞ := by rw [ENNReal.tsum_mul_right,←ENNReal.ofReal_tsum_of_nonneg h0 hW]
                exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM

private def block (j : ℤ) := Icc (j:ℝ) (j+2)

private theorem rawPairs_le_blocks (C : Config) (j : ℤ) :
    C.rawPairs (Ico (j:ℝ) (j+1)) ≤ C.count (block 0)*C.count (block j) := by
  classical
  rw [Config.rawPairs,ENNReal.tsum_prod',C.count_eq_labelSum,C.count_eq_labelSum,
    ←ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro a
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro b
  split_ifs with h
  · have ha : a.1∈block 0 := ⟨by simpa [block] using! h.1.1, by simpa [block] using! h.1.2.le.trans (by norm_num : (1:ℝ)≤2)⟩
    have hb : b.1∈block j := ⟨by linarith [h.2.1,h.1.1],by linarith [h.2.2,h.1.2]⟩
    simp [ha,hb]
  · exact zero_le

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

private theorem block_moment_shift (hX : Measurable X) (hs : Stationary P X) (j : ℤ) :
    (∫⁻ ω, ((X ω).count (block j))^2 ∂P) =
      ∫⁻ ω, ((X ω).count (block 0))^2 ∂P := by
  let f (C : Config) := (C.count (block 0))^2
  have hf : Measurable f := (Config.measurable_count measurableSet_Icc).pow_const _
  have he := congrArg (fun μ => ∫⁻ C, f C ∂μ) (hs (-(j:ℝ)))
  change (∫⁻ C, f C ∂P.map (fun ω => (X ω).translate (-(j:ℝ)))) = ∫⁻ C, f C ∂P.map X at he
  have ht : Measurable (fun ω => (X ω).translate (-(j:ℝ))) := (Config.measurable_translate _).comp hX
  rw [lintegral_map hf ht,lintegral_map hf hX] at he
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro ω
  dsimp [f]
  rw [Config.count_translate]
  congr 2
  ext x
  simp [block,add_comm]

theorem uniform_reducedPair_cells (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2) :
    ∃ M : ℝ≥0∞, M<∞ ∧ ∀ j : ℤ, reducedPairMeasure P X (Ico (j:ℝ) (j+1)) ≤ M := by
  let K := ∫⁻ ω, ((X ω).count (block 0))^2 ∂P
  have hK : K<∞ := by
    apply lt_of_eq_of_lt ?_ (hm 0 2).hasFiniteIntegral
    apply lintegral_congr
    intro ω
    simp only [block,Int.cast_zero,zero_add,Config.realCount,←ofReal_norm_eq_enorm,
      Real.norm_of_nonneg (pow_nonneg ENNReal.toReal_nonneg _),ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((X ω).count_Icc_ne_top _ _)]
  refine ⟨K+K,ENNReal.add_lt_top.mpr ⟨hK,hK⟩,?_⟩
  intro j
  have ht : Measurable (fun ω => (X ω).rawPairMeasure) := Config.measurable_rawPairMeasure.comp hX
  rw [reducedPairMeasure,Measure.bind_apply measurableSet_Ico ht.aemeasurable]
  simp_rw [Config.rawPairMeasure_apply _ measurableSet_Ico]
  calc
    _ ≤ ∫⁻ ω, ((X ω).count (block 0))^2 + ((X ω).count (block j))^2 ∂P := by
      apply lintegral_mono
      intro ω
      apply (rawPairs_le_blocks _ _).trans
      rcases le_total ((X ω).count (block 0)) ((X ω).count (block j)) with h|h
      · exact (mul_le_mul_left h _).trans (by rw [←sq]; exact le_add_left (le_refl _))
      · exact (mul_le_mul_right h _).trans (by rw [←sq]; exact le_add_right (le_refl _))
    _ = _ := by
      have hm0 : Measurable (fun ω => ((X ω).count (block 0))^2) := ((Config.measurable_count measurableSet_Icc).comp hX).pow_const 2
      rw [lintegral_add_left hm0,block_moment_shift hX hs j]

theorem integrable_cell_reducedPair (hX : Measurable X) (hs : Stationary P X)
    (hm : LocalMoment P X 2) {f : ℝ → ℂ} (hf : Measurable f) (he : HasCellEnvelope f) :
    Integrable f (reducedPairMeasure P X) := by
  obtain ⟨M,hM,hc⟩ := uniform_reducedPair_cells hX hs hm
  exact integrable_of_unitCells hf he hM hc

theorem integrable_schwartz_reducedPair (hX : Measurable X) (hs : Stationary P X)
    (hm : LocalMoment P X 2) (f : SchwartzMap ℝ ℂ) :
    Integrable f (reducedPairMeasure P X) :=
  integrable_cell_reducedPair hX hs hm f.continuous.measurable (schwartz_cellEnvelope f)

#print axioms uniform_reducedPair_cells
#print axioms integrable_cell_reducedPair
#print axioms integrable_schwartz_reducedPair
end Work2.W8
