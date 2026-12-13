module

public import Work2.W8AlignmentUpper
public import Work2.QuantUpperBudget

@[expose] public section

/-! Passing from the near-open-interval factorial mass to the closed short
pair statistic. Boundary points of the defect test are retained. -/
noncomputable section
open MeasureTheory Set
namespace Work2.Quantitative
open W8 Model
theorem short_subset {d M : ℝ} (hd : 0<d) (hd' : d<1/2) (hM : 1≤M) :
    Icc (-d) d ⊆ Ioo (-(radius M d)) (radius M d) ∪ defectSet M (radius M d) := by
  intro u hu
  by_cases hh : closeHalf (radius M d) u
  · left
    obtain ⟨k,hk⟩ := hh
    have hδ : radius M d ≤ (1/2-d)/2 := min_le_right _ _
    have hq : |(k:ℝ)/2| ≤ |u|+|u-k/2| := by
      calc
        |(k:ℝ)/2| = |u + (-(u-(k:ℝ)/2))| := by congr 1;ring
        _ ≤ |u|+ |-(u-(k:ℝ)/2)| := abs_add_le _ _
        _ = _ := by rw [abs_neg]
    have hki : |(k:ℝ)|<1 := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hq
      linarith [abs_le.mpr hu]
    have hz : k=0 := by
      have hh' := abs_lt.mp hki
      have hl : (-1:ℤ)<k := by exact_mod_cast hh'.1
      have hr : k<(1:ℤ) := by exact_mod_cast hh'.2
      omega
    simpa [hz,abs_lt] using hk
  · right
    exact ⟨hh,⟨by linarith [hu.1],by linarith [hu.2]⟩⟩

theorem short_le_near_add_defect {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Config} (hX : Measurable X) (hm : LocalMoment P X 2)
    {d M : ℝ} (hd : 0<d) (hd' : d<1/2) (hM : 1≤M) :
    shortMass P X d ≤ (factorialPairReduced P X).real (Ioo (-(radius M d)) (radius M d)) +
      defectMass P X M (radius M d) := by
  let μ := factorialPairReduced P X
  let δ := radius M d
  have hδ : δ≤ M := by
    have h := min_le_right M⁻¹ ((1/2-d)/2)
    change δ≤(1/2-d)/2 at h;linarith
  have hu : Ioo (-δ) δ ∪ defectSet M δ ⊆ Icc (-M) M := by
    rintro x (hx|hx)
    · exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    · exact hx.2
  letI := finiteOnCompacts_reducedPairMeasure hX hm
  have hle : μ≤reducedPairMeasure P X := by
    dsimp [μ];rw [reducedPairMeasure_diagonal hX];exact Measure.le_add_right le_rfl
  have hf := ne_top_of_le_ne_top (isCompact_Icc (a:=-M) (b:=M)).measure_lt_top.ne
    ((hle _).trans (measure_mono hu))
  exact (measureReal_mono (μ:=μ) (short_subset hd hd' hM) hf).trans (measureReal_union_le _ _)

theorem robust_from_alignment_estimates {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Config} (hX : Measurable X) (hm : LocalMoment P X 2)
    {d M p t : ℝ} (ht : 0<t) (hd : 0<d) (hd' : d<1/2) (hM : 1≤M)
    (hD : defectMass P X M (radius M d)≤30*t)
    (hp : p≤20/9*(factorialPairReduced P X).real (Ioo (-(radius M d)) (radius M d))+6*t)
    (hA : (factorialPairReduced P X).real (Ioo (-(radius M d)) (radius M d))≤5/16*p+50*t) :
    shortMass P X d≤200*t :=
  (robust_closure ht hp hA hD (short_le_near_add_defect hX hm hd hd' hM)).2


theorem large_window_sizes {M : ℝ} (hM : 1≤M) (ht : scale M≤1/16) :
    0<Rscale (scale M) ∧ 2*Rscale (scale M)≤M ∧ 12≤M := by
  have hp : 0<M := by linarith
  let t := scale M
  have ht0 : 0<t := scale_pos hp
  have ht1 : t≤1 := (show t≤1/16 from ht).trans (by norm_num)
  have he : Rscale t=160000*t^(-(21/16):ℝ) := by
    unfold Rscale Lscale
    rw [show -(21/16:ℝ)= -(9/8:ℝ) + -(3/16:ℝ) by norm_num,Real.rpow_add ht0];ring
  have hh := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num : -(4:ℝ) ≤ -(21/16:ℝ))
  have hneg : t^(-(4:ℝ))=(t^4)⁻¹ := by rw [Real.rpow_neg ht0.le];norm_cast
  rw [hneg] at hh
  have hh4 := hh
  have htm : t^4*M=10^24 := scale_fourth hp
  change 0<Rscale t ∧ 2*Rscale t≤M ∧ _
  rw [he]
  refine ⟨by positivity,?_,?_⟩
  · have hcalc : 320000*(t^4)⁻¹≤M := by
      rw [←div_eq_mul_inv,div_le_iff₀ (pow_pos ht0 4)]
      linarith only [htm]
    linarith only [hcalc,hh4]
  · have hbig := (scale_le_threshold hp).mp ht
    linarith only [hbig]

theorem large_defect_budget {M D : ℝ} (hM : 1≤M) (hD : D≤2*(M⁻¹)^2)
    (ht : scale M≤1/16) : D≤30*scale M := by
  let t := scale M
  have hp : 0<M := by linarith
  have htm : t^4*M=10^24 := scale_fourth hp
  have h0 : 0<t := scale_pos hp
  have ht1 : t≤1 := (show t≤1/16 from ht).trans (by norm_num)
  have hi : M⁻¹=t^4/10^24 := by field_simp;linarith only [htm]
  rw [hi] at hD
  have hh : t^8≤t := by simpa using (pow_le_pow_of_le_one h0.le ht1 (by decide : 1≤8))
  change D≤30*t
  nlinarith only [hD,hh,h0.le]
end Work2.Quantitative
