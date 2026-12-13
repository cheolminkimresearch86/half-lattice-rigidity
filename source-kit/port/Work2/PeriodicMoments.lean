module

public import Mathlib.Algebra.Order.Interval.Set.Group

public import Work2.PeriodicOccurrences

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Work2.Periodization
open Model
variable {N : ℕ}

theorem local_moments (V : ℝ) (hV : 0 < V) (y : Fin N → ℝ) (k : ℕ) :
    LocalMoment Suspension.phaseLaw (config V hV y) k := by
  classical
  intro a b
  let T := (locallyFinite V hV y 0 (a-V) b).toFinset
  have hm : Measurable (fun z => ((config V hV y z).realCount (Icc a b))^k) := ((Config.measurable_realCount measurableSet_Icc).comp (measurable_config V hV y)).pow_const k
  refine (integrable_const ((T.card:ℝ)^k)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [show ∀ᵐ z ∂Suspension.phaseLaw, z ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc] with z hz
  have hzv : 0 ≤ V*z ∧ V*z ≤ V := ⟨mul_nonneg hV.le hz.1.le, by nlinarith [mul_nonneg hV.le (sub_nonneg.mpr hz.2)]⟩
  have ht (l : Fin N × ℤ) (hl : pos V y z l ∈ Icc a b) : l ∈ T := by
    apply (locallyFinite V hV y 0 (a-V) b).mem_toFinset.mpr
    change a - V ≤ pos V y 0 l ∧ pos V y 0 l ≤ b
    have eq : pos V y z l = pos V y 0 l + V*z := by unfold pos; ring
    rw [eq] at hl
    exact ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have hb : (config V hV y z).count (Icc a b) ≤ (T.card:ℝ≥0∞) := by
    rw [count, tsum_eq_sum (s:=T) (fun l hl => Set.indicator_of_notMem (fun hh => hl (ht l hh)) _)]
    calc
      _ ≤ ∑ _l ∈ T, (1:ℝ≥0∞) := Finset.sum_le_sum (fun l _ => by by_cases h : pos V y z l ∈ Icc a b <;> simp [h])
      _ = _ := by simp
  have hr := ENNReal.toReal_mono (ENNReal.natCast_ne_top T.card) hb
  simp only [ENNReal.toReal_natCast] at hr
  simp only [Config.realCount, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ENNReal.toReal_nonneg _)]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hr k

/-- Expected multiplicity in any half-open interval. The intensity is N/V. -/
theorem expected_Ico (V : ℝ) (hV : 0 < V) (y : Fin N → ℝ) (a b : ℝ) :
    (∫⁻ z, (config V hV y z).count (Ico a b) ∂Suspension.phaseLaw) =
      (N:ℝ≥0∞) * ENNReal.ofReal ((b-a)/V) := by
  let f (i : Fin N) := (Ico ((a-y i)/V) ((b-y i)/V)).indicator (fun _ => (1:ℝ≥0∞))
  have he (i : Fin N) (k : ℤ) (z : ℝ) :
      (Ico a b).indicator (fun _ => (1:ℝ≥0∞)) (pos V y z (i,k)) = f i (z+k) := by
    classical
    have h : pos V y z (i,k) ∈ Ico a b ↔ z+k ∈ Ico ((a-y i)/V) ((b-y i)/V) := by
      simp only [pos,mem_Ico,div_le_iff₀ hV,lt_div_iff₀ hV]
      constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
    by_cases hp : pos V y z (i,k) ∈ Ico a b
    · simp [f, hp, h.mp hp]
    · simp [f, hp, h.not.mp hp]
  have hi (i : Fin N) : (∫⁻ z, ∑' k : ℤ, f i (z+k) ∂Suspension.phaseLaw) = ENNReal.ofReal ((b-a)/V) := by
    have hm : Measurable (f i) := measurable_const.indicator measurableSet_Ico
    have hk (k : ℤ) : Measurable (fun z : ℝ => f i (z+k)) := hm.comp (measurable_id.add_const _)
    rw [lintegral_tsum (fun k => (hk k).aemeasurable)]
    have hs (k : ℤ) : (∫⁻ z, f i (z+k) ∂Suspension.phaseLaw) = ∫⁻ z in Ioc (k:ℝ) (k+1), f i z := by
      have heq : (fun z : ℝ => z+k) ⁻¹' Ioc (k:ℝ) (k+1) = Ioc 0 1 := by ext z; simp
      change ∫⁻ z in Ioc (0:ℝ) 1, _ = _
      rw [← heq]
      exact (measurePreserving_add_right (volume : Measure ℝ) k).setLIntegral_comp_preimage measurableSet_Ioc hm
    simp_rw [hs]
    rw [← lintegral_iUnion (fun j : ℤ => measurableSet_Ioc) (Set.pairwise_disjoint_Ioc_intCast ℝ)]
    simp [iUnion_Ioc_intCast, f, lintegral_indicator measurableSet_Ico, Real.volume_Ico, sub_div]
  simp_rw [count, ENNReal.tsum_prod', he]
  rw [lintegral_tsum]
  · simp [hi,tsum_fintype]
  · intro i
    exact (Measurable.tsum (fun k : ℤ => (measurable_const.indicator measurableSet_Ico).comp
      (measurable_id.add_const (k:ℝ)))).aemeasurable

end Work2.Periodization
