module

public import Work2.Intensity
public import Work2.LocalMoments
public import Mathlib.Topology.Bornology.Real

@[expose] public section

/-! Equivalences used when reading the published hypotheses. The topological
support is expressed by the neighborhood characterization of support of a
Borel measure. No prior enumeration or measurable selection of a phase enters. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Work2.Model
namespace Config

theorem occupied_iff_positive_open (C : Config) (x : ℝ) :
    C.mult x ≠ 0 ↔ ∀ U : Set ℝ, IsOpen U → x ∈ U → 0 < C.countingMeasure U := by
  constructor
  · intro h U _ hx
    have he : C.countingMeasure {x} = (C.mult x : ℝ≥0∞) := by
      rw [countingMeasure_apply _ (measurableSet_singleton _), count_singleton]
    exact (show 0<C.countingMeasure {x} by rw [he]; exact_mod_cast Nat.pos_of_ne_zero h).trans_le
      (measure_mono (singleton_subset_iff.mpr hx))
  · intro h hx
    let A := {y : ℝ | y ∈ Icc (x-1) (x+1) ∧ C.mult y ≠ 0}
    let U := Ioo (x-1) (x+1) \ A
    have ho : IsOpen U := isOpen_Ioo.sdiff (C.locallyFinite _ _).isClosed
    have hxu : x ∈ U := ⟨⟨by linarith,by linarith⟩,fun e => e.2 hx⟩
    have hz : C.countingMeasure U = 0 := by
      rw [countingMeasure_apply _ ho.measurableSet, count]
      apply ENNReal.tsum_eq_zero.mpr
      intro y
      by_cases hy : y∈U
      · have hm : C.mult y=0 := by
          by_contra hn
          exact hy.2 ⟨⟨hy.1.1.le,hy.1.2.le⟩,hn⟩
        simp [hy,hm]
      · simp [hy]
    exact (h U ho hxu).ne' hz

theorem latticeSupported_iff_arbitrary_translate (C : Config) :
    C.LatticeSupported ↔ ∃ t : ℝ, C.OnHalfLattice t := by
  constructor
  · rintro ⟨t,_,hs⟩
    exact ⟨t,hs⟩
  · rintro ⟨t,hs⟩
    refine ⟨Int.fract (2*t)/2, ⟨div_nonneg (Int.fract_nonneg _) (by norm_num), by linarith [Int.fract_lt_one (2*t)]⟩,?_⟩
    intro x hx
    obtain ⟨k,rfl⟩ := hs x hx
    refine ⟨k+⌊2*t⌋,?_⟩
    push_cast
    linarith [Int.floor_add_fract (2*t)]

end Config

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem localMoment_iff_bounded (hX : Measurable X) (k : ℕ) :
    LocalMoment P X k ↔ ∀ s : Set ℝ, MeasurableSet s → Bornology.IsBounded s →
      Integrable (fun ω => ((X ω).realCount s)^k) P := by
  constructor
  · intro hm s hs hb
    obtain ⟨a,ha⟩ := hb.bddBelow
    obtain ⟨b,hb'⟩ := hb.bddAbove
    have hsub : s ⊆ Icc a b := fun _ hx => ⟨ha hx,hb' hx⟩
    have hmeas := ((Config.measurable_realCount hs).comp hX).pow_const k
    apply (hm a b).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    change ‖(X ω).realCount s ^k‖ ≤ (X ω).realCount (Icc a b) ^ k
    rw [Real.norm_of_nonneg (pow_nonneg (show 0 ≤ (X ω).realCount s from ENNReal.toReal_nonneg) _)]
    apply pow_le_pow_left₀ ENNReal.toReal_nonneg
    unfold Config.realCount
    rw [← Config.countingMeasure_apply _ hs, ← Config.countingMeasure_apply _ measurableSet_Icc]
    exact ENNReal.toReal_mono (isCompact_Icc.measure_lt_top.ne) (measure_mono hsub)
  · intro h a b
    exact h _ measurableSet_Icc isCompact_Icc.isBounded

theorem unitIntensity_iff_mean_volume (hX : Measurable X) :
    UnitIntensity P X ↔ P.bind (fun ω => (X ω).countingMeasure) = volume := by
  refine ⟨meanMeasure_eq_volume hX,?_⟩
  intro hm a b hab
  have he := congrArg (fun μ : Measure ℝ => μ (Ico a b)) hm
  have hM : Measurable (fun ω => (X ω).countingMeasure) := Config.measurable_countingMeasure.comp hX
  change P.bind (fun ω => (X ω).countingMeasure) (Ico a b) = volume (Ico a b) at he
  rw [Measure.bind_apply measurableSet_Ico hM.aemeasurable, Real.volume_Ico] at he
  have hle := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hle
  rw [← hle]
  unfold Config.realCount
  simp_rw [← Config.countingMeasure_apply _ measurableSet_Ico]
  rw [integral_toReal]
  · exact ((Measure.measurable_coe measurableSet_Ico).comp hM).aemeasurable
  · exact ae_of_all _ fun _ => measure_Ico_lt_top

/-- The sample's positive Borel gap measure, including the same occurrence. -/
def Config.rawPairMeasure (C : Config) : Measure ℝ := by
  classical
  exact Measure.sum (fun p : C.Label × C.Label =>
    if p.1.1 ∈ Ico (0:ℝ) 1 then Measure.dirac (p.2.1-p.1.1) else 0)

theorem Config.rawPairMeasure_apply (C : Config) {s : Set ℝ} (hs : MeasurableSet s) :
    C.rawPairMeasure s = C.rawPairs s := by
  classical
  rw [Config.rawPairMeasure, Measure.sum_apply _ hs, Config.rawPairs]
  apply tsum_congr
  intro p
  by_cases h : p.1.1 ∈ Ico (0:ℝ) 1 <;> by_cases g : p.2.1-p.1.1 ∈ s <;>
    simp [h,g,Measure.dirac_apply' _ hs,Set.indicator]

theorem Config.measurable_rawPairMeasure : Measurable Config.rawPairMeasure := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [Config.rawPairMeasure_apply _ hs]
  exact Config.measurable_rawPairs hs

def reducedPairMeasure (P : Measure Ω) (X : Ω → Config) : Measure ℝ :=
  P.bind (fun ω => (X ω).rawPairMeasure)

theorem pairConclusion_iff_measure_eq (hX : Measurable X) :
    PairConclusion P X ↔ reducedPairMeasure P X = pairMeasure := by
  have hm : Measurable (fun ω => (X ω).rawPairMeasure) := Config.measurable_rawPairMeasure.comp hX
  have he (s : Set ℝ) (hs : MeasurableSet s) :
      reducedPairMeasure P X s = ∫⁻ ω, (X ω).rawPairs s ∂P := by
    rw [reducedPairMeasure,Measure.bind_apply hs hm.aemeasurable]
    simp_rw [Config.rawPairMeasure_apply _ hs]
  constructor
  · intro h
    exact Measure.ext fun s hs => (he s hs).trans (h s hs)
  · intro h s hs
    rw [← he s hs,h]

#print axioms Config.rawPairMeasure_apply
#print axioms Config.measurable_rawPairMeasure
#print axioms pairConclusion_iff_measure_eq
#print axioms Config.occupied_iff_positive_open
#print axioms Config.latticeSupported_iff_arbitrary_translate
#print axioms localMoment_iff_bounded
#print axioms unitIntensity_iff_mean_volume
end Work2.Model
