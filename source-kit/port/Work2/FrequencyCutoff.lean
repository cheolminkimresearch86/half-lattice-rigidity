module

public import Work2.ConditionalMass
public import Work2.SmoothSchwartz
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! An explicit countable family of smooth, compact, strictly interior,
real-even frequency tests determines the mass needed in Section 5. -/

open MeasureTheory Filter Set Metric ProbabilityTheory
open scoped BigOperators Topology
namespace Work2.Windows

noncomputable def spectralCutoff (n : ℕ) : ContDiffBump (0:ℝ) where
  rIn := 1/2 - (1/((n:ℝ)+1))/4
  rOut := 1/2 - (1/((n:ℝ)+1))/8
  rIn_pos := by
    have h : 1/((n:ℝ)+1) ≤ 1 := (div_le_one₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  rIn_lt_rOut := by
    have h : 0 < 1/((n:ℝ)+1) := by positivity
    linarith

theorem spectralCutoff_strict (n : ℕ) :
    tsupport (spectralCutoff n) ⊆ Ioo (-(1/2):ℝ) (1/2) := by
  rw [(spectralCutoff n).tsupport_eq]
  intro x hx
  have h := mem_closedBall_iff_norm.mp hx
  simp only [sub_zero, Real.norm_eq_abs, spectralCutoff] at h
  have hp : 0 < 1/((n:ℝ)+1) := by positivity
  rcases abs_le.mp h with ⟨hl,hr⟩
  constructor <;> linarith

theorem cutoff_tendsto_indicator (x : ℝ) :
    Tendsto (fun n => spectralCutoff n x) atTop
      (𝓝 ((Ioo (-(1/2):ℝ) (1/2)).indicator 1 x)) := by
  by_cases hx : x ∈ Ioo (-(1/2):ℝ) (1/2)
  · rw [Set.indicator_of_mem hx]
    have habs : |x| < 1/2 := abs_lt.mpr hx
    have hlim : Tendsto (fun n : ℕ => (spectralCutoff n).rIn) atTop (𝓝 (1/2:ℝ)) := by
      simpa [spectralCutoff] using (tendsto_const_nhds (x := (1/2:ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.div_const 4)
    apply tendsto_const_nhds.congr'
    filter_upwards [hlim.eventually_const_le habs] with n hn
    exact ((spectralCutoff n).one_of_mem_closedBall (by simpa [mem_closedBall,Real.dist_eq] using hn)).symm
  · rw [Set.indicator_of_notMem hx]
    apply tendsto_const_nhds.congr'
    apply Eventually.of_forall
    intro n
    change 0 = spectralCutoff n x
    symm
    by_contra h
    exact hx (spectralCutoff_strict n (subset_tsupport _ h))

theorem integrals_cutoff_tendsto (τ : Measure ℝ) [IsFiniteMeasure τ] :
    Tendsto (fun n => ∫ x, spectralCutoff n x ∂τ) atTop
      (𝓝 (τ.real (Ioo (-(1/2):ℝ) (1/2)))) := by
  rw [← integral_indicator_one measurableSet_Ioo]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (spectralCutoff n).continuous.aestronglyMeasurable) (integrable_const _)
  · intro n
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (spectralCutoff n).nonneg]
    exact (spectralCutoff n).le_one
  · exact ae_of_all _ cutoff_tendsto_indicator

theorem interior_mass_of_cutoff_matching (τ : Measure ℝ) [IsFiniteMeasure τ]
    (hm : ∀ n : ℕ, (∫ x, spectralCutoff n x ∂τ) =
      ∫ x in Ioo (-(1/2):ℝ) (1/2), spectralCutoff n x ∂triangleDensity) :
    τ.real (Ioo (-(1/2):ℝ) (1/2)) = 1/4 := by
  let B := Ioo (-(1/2):ℝ) (1/2)
  have hfin : triangleDensity B ≠ ⊤ := by
    intro h
    have h0 : triangleDensity.real B = 0 := by simp [measureReal_def,h]
    linarith [triangle_mass_interior]
  letI : IsFiniteMeasure (triangleDensity.restrict B) := ⟨by simpa using hfin.lt_top⟩
  have hb := integrals_cutoff_tendsto (triangleDensity.restrict B)
  have ha := integrals_cutoff_tendsto τ
  simp_rw [hm] at ha
  have hh := tendsto_nhds_unique ha hb
  simpa [B,measureReal_def,Measure.restrict_apply measurableSet_Ioo] using
    (hh.trans (show (triangleDensity.restrict B).real B = 1/4 by
      simpa [measureReal_def,Measure.restrict_apply measurableSet_Ioo,B] using triangle_mass_interior))

open scoped ContDiff FourierTransform

/-- Complex Fourier data of the explicit real-even cutoff. -/
noncomputable def cutoffTransform (n : ℕ) : SchwartzMap ℝ ℂ :=
  Work2.schwartzOfCompactSmooth (fun x : ℝ => (spectralCutoff n x : ℂ))
    (Complex.ofRealCLM.contDiff.comp (spectralCutoff n).contDiff)
    ((spectralCutoff n).hasCompactSupport.comp_left Complex.ofReal_zero)

/-- The physical Schwartz test obtained by inverse Fourier transformation. -/
noncomputable def cutoffTest (n : ℕ) : SchwartzMap ℝ ℂ :=
  (FourierTransform.fourierCLE ℂ (SchwartzMap _ _)).symm (cutoffTransform n)

theorem fourier_cutoffTest (n : ℕ) (x : ℝ) :
    𝓕 (cutoffTest n) x = (spectralCutoff n x : ℂ) :=
  DFunLike.congr_fun ((FourierTransform.fourierCLE ℂ (SchwartzMap _ _)).apply_symm_apply (cutoffTransform n)) x

private theorem cutoff_inv_real (n : ℕ) (x : ℝ) :
    star (𝓕⁻ (cutoffTransform n : ℝ → ℂ) x) = 𝓕 (cutoffTransform n : ℝ → ℂ) x := by
  change (starRingEnd ℂ) (𝓕⁻ (cutoffTransform n : ℝ → ℂ) x) = _
  rw [Real.fourierInv_eq',Real.fourier_eq',← integral_conj]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change (starRingEnd ℂ) (Complex.exp _ * ((spectralCutoff n t : ℝ):ℂ)) = Complex.exp _ * ((spectralCutoff n t : ℝ):ℂ)
  simp [← Complex.exp_conj, mul_neg, neg_mul, Complex.conj_ofNat]

theorem cutoffTest_even (n : ℕ) (x : ℝ) : cutoffTest n (-x) = cutoffTest n x := by
  have he (t : ℝ) : cutoffTransform n (-t) = cutoffTransform n t := by
    change ((spectralCutoff n (-t) : ℝ):ℂ) = _
    rw [(spectralCutoff n).neg]
    rfl
  simp only [cutoffTest, FourierTransform.fourierCLE_symm_apply, SchwartzMap.fourierInv_coe]
  rw [Real.fourierInv_eq_fourier_neg, neg_neg,Real.fourierInv_eq_fourier_comp_neg]
  simp only [he]

theorem cutoffTest_real (n : ℕ) (x : ℝ) : star (cutoffTest n x) = cutoffTest n x := by
  simp only [cutoffTest,FourierTransform.fourierCLE_symm_apply, SchwartzMap.fourierInv_coe]
  rw [cutoff_inv_real,Real.fourierInv_eq_fourier_comp_neg]
  refine congrArg (fun v : ℝ → ℂ => 𝓕 v x) ?_
  funext t
  change (spectralCutoff n t : ℂ) = (spectralCutoff n (-t) : ℂ)
  rw [(spectralCutoff n).neg]

#print axioms fourier_cutoffTest
#print axioms cutoffTest_even
#print axioms cutoffTest_real
#print axioms spectralCutoff_strict
#print axioms integrals_cutoff_tendsto
#print axioms interior_mass_of_cutoff_matching
end Work2.Windows
