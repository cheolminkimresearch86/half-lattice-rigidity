module

public import Work2.W8PositiveSquare

@[expose] public section

/-! The manuscript's literal class of continuous compact frequency weights
with summable inverse-transform cell bounds. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ComplexConjugate FourierTransform
namespace Work2.W8
open Model

def AdmissibleWeight (b : ℝ → ℝ) : Prop :=
  Continuous b ∧ HasCompactSupport b ∧ HasCellEnvelope (inverseWeight b)

theorem integrable_cell_volume {f : ℝ → ℂ} (hf : Measurable f) (h : HasCellEnvelope f) : Integrable f :=
  integrable_of_unitCells hf h (M:=1) (by norm_num) (fun j => by simp [Real.volume_Ico])

theorem pairing_admissible_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}
    (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {b : ℝ → ℝ} (h : AdmissibleWeight b) (hb : 0≤b) : 0≤pairing (reducedPairMeasure P X) b := by
  have hi : Integrable b := h.1.integrable_of_hasCompactSupport h.2.1
  exact pairing_nonneg hX hs hm hi (integrable_cell_reducedPair hX hs hm (continuous_inverseWeight hi).measurable h.2.2) hb

theorem pairing_admissible_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}
    (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {b c : ℝ → ℝ} (hb : AdmissibleWeight b) (hc : AdmissibleWeight c) (hle : b≤c) :
    pairing (reducedPairMeasure P X) b≤pairing (reducedPairMeasure P X) c := by
  have bi : Integrable b := hb.1.integrable_of_hasCompactSupport hb.2.1
  have ci : Integrable c := hc.1.integrable_of_hasCompactSupport hc.2.1
  exact pairing_mono hX hs hm bi ci (integrable_cell_reducedPair hX hs hm (continuous_inverseWeight bi).measurable hb.2.2)
    (integrable_cell_reducedPair hX hs hm (continuous_inverseWeight ci).measurable hc.2.2) hle

theorem sinePairing_admissible {b : ℝ → ℝ} (h : AdmissibleWeight b) :
    sinePairing b = b 0 + ∫ ξ, b ξ*min |ξ| 1 := by
  have hi : Integrable b := h.1.integrable_of_hasCompactSupport h.2.1
  exact sinePairing_formula h.1 hi (integrable_cell_volume (continuous_inverseWeight hi).measurable h.2.2)

theorem weight_window_admissible {g : ℝ → ℂ} (hc : Continuous g) (hg : Integrable g)
    (he : HasCellEnvelope g) (hf : HasCompactSupport (𝓕 g)) :
    AdmissibleWeight (fun ξ => ‖𝓕 g ξ‖^2) := by
  refine ⟨(continuous_fourier_wave hg).norm.pow 2,?_,?_⟩
  · apply HasCompactSupport.intro (K:=tsupport (𝓕 g)) hf
    intro x hx
    have hz : 𝓕 g x = 0 := by
      by_contra hp
      exact hx (subset_tsupport _ hp)
    simp [hz]
  · simpa only [show inverseWeight (fun ξ => ‖𝓕 g ξ‖^2) = autocorrelation g from funext
        (fourier_autocorrelation hc hg (continuous_transform_integrable_of_compact hg hf))]
      using autocorrelation_cellEnvelope he

theorem pairing_is_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}
    (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {b : ℝ → ℝ} (hb : Integrable b) (hi : Integrable (inverseWeight b) (reducedPairMeasure P X)) :
    (∫ u,inverseWeight b u ∂reducedPairMeasure P X) = (pairing (reducedPairMeasure P X) b:ℂ) := by
  let μ := reducedPairMeasure P X
  let A (n : ℕ) := ∫ u, (tent (n+1:ℝ) u:ℂ)*inverseWeight b u ∂μ
  have hlim : Tendsto A atTop (𝓝 (∫ u,inverseWeight b u ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun u => ‖inverseWeight b u‖)
    · intro n
      exact (show Continuous (fun u : ℝ => (tent (n+1:ℝ) u:ℂ)) by unfold tent;fun_prop).aestronglyMeasurable.mul hi.aestronglyMeasurable
    · exact hi.norm
    · intro n; exact ae_of_all _ (fun u => by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (tent_le_one (by positivity) _))
    · apply ae_of_all;intro u
      have ht := (tendsto_tent u).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa using! (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const (inverseWeight b u)
  apply tendsto_nhds_unique hlim
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp (tent_limit μ hi)).congr'
  apply Eventually.of_forall
  intro n
  dsimp [A,μ]
  rw [←finite_interval_square hX hs hm (by positivity) hb hi,Complex.ofReal_re]

#print axioms pairing_admissible_nonneg
#print axioms pairing_admissible_mono
#print axioms sinePairing_admissible
#print axioms weight_window_admissible
#print axioms pairing_is_real
end Work2.W8
