module

public import Work2.ConditionalMass
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! The frequency-box area entering the conditional sine reference:
two independent uniform coordinates on the unit interval have sum
in (-1/2,1/2) with probability 3/4. -/
open MeasureTheory Set
namespace Work2.Windows

noncomputable def openBand : Set ℝ := Ioo (-(1/2):ℝ) (1/2)
noncomputable def boxLaw : Measure ℝ := volume.restrict openBand

instance : IsProbabilityMeasure boxLaw where
  measure_univ := by simp [boxLaw, openBand, Real.volume_Ioo]; norm_num

theorem box_slice_length (u : ℝ) (hu : u ∈ openBand) :
    (∫ v, openBand.indicator (fun _ => (1:ℝ)) (u+v) ∂boxLaw) = 1-|u| := by
  let A := Ioo (-(1/2)-u) (1/2-u)
  have hin (v : ℝ) : openBand.indicator (fun _ => (1:ℝ)) (u+v) = A.indicator 1 v := by
    have h : u+v ∈ openBand ↔ v ∈ A := by
      change (-(1/2) < u+v ∧ u+v < 1/2) ↔ (-(1/2)-u < v ∧ v<1/2-u)
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    by_cases hv : v ∈ A <;> simp [h,hv]
  simp_rw [hin]
  rw [integral_indicator_one measurableSet_Ioo,measureReal_def,boxLaw,Measure.restrict_apply measurableSet_Ioo]
  change (volume (Ioo (-(1/2)-u) (1/2-u) ∩ Ioo (-(1/2):ℝ) (1/2))).toReal = _
  rw [Ioo_inter_Ioo, Real.volume_Ioo, ENNReal.toReal_ofReal']
  obtain ⟨h₁,h₂⟩ := hu
  change -(1/2 : ℝ) < u at h₁
  change u < (1/2 : ℝ) at h₂
  simp only [abs_eq_max_neg, max_def,min_def]
  split_ifs <;> linarith

theorem box_sum_probability :
    (∫ z : ℝ × ℝ, openBand.indicator (fun _ => (1:ℝ)) (z.1+z.2)
      ∂boxLaw.prod boxLaw) = 3/4 := by
  have hI : Integrable (fun z : ℝ × ℝ => openBand.indicator (fun _ => (1:ℝ)) (z.1+z.2))
      (boxLaw.prod boxLaw) := by
    apply (integrable_const 1).mono'
    · exact ((measurable_const.indicator measurableSet_Ioo).comp
        (measurable_fst.add measurable_snd)).aestronglyMeasurable
    · apply ae_of_all
      intro z
      by_cases h : z.1+z.2 ∈ openBand <;> simp [h]
  rw [integral_prod _ hI]
  have hh : (∫ u, ∫ v, openBand.indicator (fun _ => (1:ℝ)) (u+v) ∂boxLaw ∂boxLaw) =
      ∫ u, 1-|u| ∂boxLaw := integral_congr_ae
        ((ae_restrict_mem (μ := (volume:Measure ℝ)) (s := openBand) measurableSet_Ioo).mono box_slice_length)
  rw [hh]
  have ha : Integrable (fun x : ℝ => |x|) boxLaw := by
    apply (integrable_const 1).mono' continuous_abs.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) (s := openBand) measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact le_trans (abs_lt.mpr hx).le (by norm_num)
  have hval : (∫ x, |x| ∂boxLaw) = 1/4 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x => abs_nonneg x)) continuous_abs.aestronglyMeasurable]
    simpa [triangleDensity,measureReal_def,withDensity_apply,boxLaw,openBand] using triangle_mass_interior
  rw [integral_sub (integrable_const _) ha,hval]
  norm_num

#print axioms box_slice_length
#print axioms box_sum_probability
end Work2.Windows
