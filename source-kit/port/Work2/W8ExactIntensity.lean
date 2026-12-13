module

public import Work2.W8ExactEvent
public import Work2.RealErgodic
public import Work2.Formulation
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-! The conditioned intensity from the printed finite-window density argument. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace Work2.W8
open Model Windows
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem count_half_window (C : Config) (hl : C.LatticeSupported) (k : ℕ) :
    C.realCount (Ico 0 ((k:ℝ)/2)) = ∑ j ∈ Finset.range k, (C.occupation (j:ℤ):ℝ) := by
  obtain ⟨θ,hθ,hs⟩ := hl
  induction k with
  | zero => simp [Config.realCount, Config.count]
  | succ k ih =>
    let a := (k:ℝ)/2
    let b := ((k+1:ℕ):ℝ)/2
    have hab : a ≤ b := by dsimp [a,b]; push_cast; linarith
    have h0a : (0:ℝ) ≤ a := by dsimp [a]; positivity
    have hb : b = a+1/2 := by dsimp [a,b]; push_cast; ring
    have hr (s : Set ℝ) (hs : MeasurableSet s) : C.realCount s = C.countingMeasure.real s := by
      rw [Config.realCount,measureReal_def,Config.countingMeasure_apply _ hs]
    have ho : C.countingMeasure.real (Ico a b) = C.occupation (k:ℤ) := by
      rw [← hr _ measurableSet_Ico, hb, Config.occupation_eq_mult C hθ hs]
      exact Config.realCount_halfCell C hθ hs _
    change C.realCount (Ico 0 b) = _
    have hd : Disjoint (Ico 0 a) (Ico a b) := Set.disjoint_left.mpr (fun _ ha hb => (not_lt_of_ge hb.1) ha.2)
    rw [hr _ measurableSet_Ico, ← Ico_union_Ico_eq_Ico h0a hab, measureReal_union
      hd measurableSet_Ico measure_Ico_lt_top.ne measure_Ico_lt_top.ne,
      ← hr _ measurableSet_Ico, ih, ho, Finset.sum_range_succ]

theorem count_eq_normalized_window (C : Config) (hl : C.LatticeSupported) (m : ℕ) (hm : m ≠ 0) :
    C.realCount (Ico 0 (m:ℝ)) / (m:ℝ) = zZero m C.occupation := by
  have hh := count_half_window C hl (2*m)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hh
  rw [show (2*(m:ℝ))/2 = m by ring] at hh
  rw [hh]; rfl

private theorem expected_count (hX : Measurable X) (a b : ℝ) :
    (∫ ω, (X ω).realCount (Ico a b) ∂P) =
      (P.bind (fun ω => (X ω).countingMeasure)).real (Ico a b) := by
  have hm : Measurable (fun ω => (X ω).countingMeasure) := Config.measurable_countingMeasure.comp hX
  rw [measureReal_def, Measure.bind_apply measurableSet_Ico hm.aemeasurable]
  unfold Config.realCount
  simp_rw [← Config.countingMeasure_apply _ measurableSet_Ico]
  exact integral_toReal ((Measure.measurable_coe measurableSet_Ico).comp hm).aemeasurable
    (ae_of_all _ fun _ => measure_Ico_lt_top)

theorem mean_invariant (hX : Measurable X) (hs : Stationary P X) :
    (P.bind (fun ω => (X ω).countingMeasure)).IsAddLeftInvariant := by
  have hm : Measurable (fun ω => (X ω).countingMeasure) := Config.measurable_countingMeasure.comp hX
  constructor
  intro t
  ext s hS
  let f := fun C : Config => C.count s
  have hf : Measurable f := Config.measurable_count hS
  have h := congrArg (fun ν : Measure Config => ∫⁻ C, f C ∂ν) (hs t)
  have ht : Measurable (fun ω => (X ω).translate t) := (Config.measurable_translate t).comp hX
  change (∫⁻ C, f C ∂P.map (fun ω => (X ω).translate t)) = ∫⁻ C, f C ∂P.map X at h
  rw [lintegral_map hf ht, lintegral_map hf hX] at h
  rw [Measure.map_apply (measurable_const_add t) hS, Measure.bind_apply ((measurable_const_add t) hS) hm.aemeasurable,
    Measure.bind_apply hS hm.aemeasurable]
  calc
    _ = ∫⁻ ω, (X ω).count ((fun x => t+x) ⁻¹' s) ∂P := lintegral_congr fun ω =>
      Config.countingMeasure_apply (X ω) ((measurable_const_add t) hS)
    _ = ∫⁻ ω, (X ω).count s ∂P := by simpa only [f, Config.count_translate, add_comm t] using! h
    _ = _ := lintegral_congr fun ω => (Config.countingMeasure_apply (X ω) hS).symm

theorem unit_intensity_conditioned [IsProbabilityMeasure P] (hX : Measurable X)
    (hs : Stationary P X) (hu : UnitIntensity P X) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported)
    {c : ℝ} (hY : ∀ i, MemLp (centeredOccupation i) 2 (occupationLaw P X))
    (hcov : PairCovarianceFormula (occupationLaw P X) c) (hp : P (unitEvent X) ≠ 0) :
    UnitIntensity (cond P (unitEvent X)) X := by
  let E := unitEvent X
  let F := vacant 1 ∪ vacant 0
  let Q := occupationLaw P X
  let ν := cond P E
  let μ := ν.bind (fun ω => (X ω).countingMeasure)
  letI : IsProbabilityMeasure Q := occupationLaw_probability hX
  have hm : Measurable (fun ω => (X ω).countingMeasure) := Config.measurable_countingMeasure.comp hX
  have hF : MeasurableSet F := (measurableSet_vacant 1).union (measurableSet_vacant 0)
  have hpre : E =ᵐ[P] (Config.occupation ∘ X) ⁻¹' F := by
    filter_upwards [hl] with ω h
    exact Config.unitSupported_iff_vacant _ h
  have hmass : Q.real F = P.real E := by
    rw [measureReal_def, measureReal_def, show Q F = P ((Config.occupation ∘ X) ⁻¹' F) from
      Measure.map_apply (Config.measurable_occupation.comp hX) hF, measure_congr hpre.symm]
  have hlim := (restricted_window_limits (Q := Q) hY hcov hF).1
  have hmom : Tendsto (fun m : ℕ => ∫ ω in E, zZero m (X ω).occupation ∂P) atTop (𝓝 (P.real E)) := by
    rw [← hmass]
    apply hlim.congr
    intro m
    have hz : Measurable (zZero m) := by
      unfold zZero centeredWindow
      apply Measurable.div_const
      apply Finset.measurable_sum
      intro i _
      exact (measurable_of_countable _).comp (measurable_pi_apply _)
    rw [setIntegral_congr_set hpre]
    exact setIntegral_map hF hz.aestronglyMeasurable (Config.measurable_occupation.comp hX).aemeasurable
  have hL : Tendsto (fun m : ℕ => (∫ ω, (X ω).realCount (Ico 0 (m:ℝ)) ∂ν)/(m:ℝ)) atTop (𝓝 1) := by
    have hpr : P.real E ≠ 0 := (ENNReal.toReal_pos hp (measure_ne_top P E)).ne'
    have hh := hmom.const_mul ((P E)⁻¹.toReal)
    rw [ENNReal.toReal_inv, ← measureReal_def, inv_mul_cancel₀ hpr] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [←integral_div, show ν = (P E)⁻¹ • P.restrict E from rfl, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hl] with ω hw
    exact (count_eq_normalized_window _ hw m (by omega)).symm
  letI : μ.IsAddLeftInvariant := mean_invariant hX (stationary_unitEvent hX hs)
  letI : IsFiniteMeasureOnCompacts μ := by
    constructor
    intro K hK
    have hk := hK.measurableSet
    have hmono : (∫⁻ ω in E, (X ω).countingMeasure K ∂P) ≤ ∫⁻ ω, (X ω).countingMeasure K ∂P :=
      lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
    have he := congrArg (fun m : Measure ℝ => m K) (meanMeasure_eq_volume hX hu)
    change P.bind (fun ω => (X ω).countingMeasure) K = volume K at he
    rw [Measure.bind_apply hk hm.aemeasurable] at he
    change (cond P E).bind (fun ω => (X ω).countingMeasure) K < ⊤
    rw [Measure.bind_apply hk hm.aemeasurable, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hp).lt_top ((hmono.trans_eq he).trans_lt hK.measure_lt_top)
  have hμ := Measure.isAddLeftInvariant_eq_smul μ (volume : Measure ℝ)
  let r := Measure.addHaarScalarFactor μ (volume : Measure ℝ)
  have hconst : Tendsto (fun m : ℕ => (∫ ω, (X ω).realCount (Ico 0 (m:ℝ)) ∂ν)/(m:ℝ)) atTop (𝓝 (r:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [expected_count hX]
    change _ = μ.real (Ico 0 (m:ℝ))/(m:ℝ)
    rw [measureReal_def, hμ, Measure.smul_apply, Real.volume_Ico, sub_zero]
    have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    simp [r, ENNReal.smul_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg m),hm']
  have hr : (r:ℝ) = 1 := tendsto_nhds_unique hconst hL
  have hr' : r = 1 := by exact_mod_cast hr
  apply (unitIntensity_iff_mean_volume hX).2
  change μ = volume
  change μ = r • volume at hμ
  simpa [hr'] using! hμ

#print axioms count_eq_normalized_window
#print axioms unit_intensity_conditioned
end Work2.W8
