module

public import Mathlib.Algebra.Order.Interval.Set.Group

public import Work2.W8PositiveCells
public import Work2.W8PositiveAutocorrelation

@[expose] public section

/-! Absolute convergence of the full ordinary quadratic statistic for windows
with summable unit-cell bounds. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform ComplexConjugate Topology
namespace Work2.W8
open Model

private theorem cellIntegral_le {μ : Measure ℝ} {h : ℝ → ℝ≥0∞} {A : ℤ → ℝ≥0∞}
    (hh : ∀ (k : ℤ) x, x∈Ico (k:ℝ) (k+1) → h x≤A k) {M : ℝ≥0∞}
    (hm : ∀ k : ℤ, μ (Ico (k:ℝ) (k+1))≤M) :
    (∫⁻ x, h x ∂μ) ≤ (∑' k, A k)*M := by
  have he := lintegral_iUnion (μ:=μ) (fun _ => measurableSet_Ico) (pairwise_disjoint_Ico_intCast ℝ) h
  rw [iUnion_Ico_intCast,Measure.restrict_univ] at he
  rw [he,←ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro k
  exact (setLIntegral_mono' measurableSet_Ico (hh k)).trans
    (by rw [setLIntegral_const]; exact mul_le_mul_right (hm k) _)

private theorem adjacent_cells {x u : ℝ} {j k : ℤ} (hx : x∈Ico (j:ℝ) (j+1))
    (hu : u∈Ico (k:ℝ) (k+1)) :
    x+u∈Ico ((j+k:ℤ):ℝ) ((j+k:ℤ)+1) ∨ x+u∈Ico ((j+k+1:ℤ):ℝ) ((j+k+1:ℤ)+1) := by
  push_cast
  by_cases h : x+u<(j:ℝ)+k+1
  · exact Or.inl ⟨by linarith [hx.1,hu.1],h⟩
  · exact Or.inr ⟨le_of_not_gt h,by linarith [hx.2,hu.2]⟩

theorem integrable_window_product {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℂ}
    (hc : Measurable g) (hg : Integrable g) (he : HasCellEnvelope g) {M : ℝ≥0∞}
    (hM : M<∞) (hμ : ∀ j : ℤ, μ (Ico (j:ℝ) (j+1))≤M) :
    Integrable (fun z : ℝ×ℝ => conj (g z.1)*g (z.1+z.2)) (volume.prod μ) := by
  obtain ⟨W,hs,hn,hb⟩ := he
  let A (j : ℤ) := ENNReal.ofReal (W j)
  have hA : (∑' j, A j)<∞ := by
    dsimp [A]
    rw [←ENNReal.ofReal_tsum_of_nonneg hn hs]
    exact ENNReal.ofReal_lt_top
  let K := ((∑' j, A j)+(∑' j,A j))*M
  have hK : K<∞ := ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hA,hA⟩) hM
  have sh (j : ℤ) : (∑' k, A (j+k))=∑' k,A k := (Equiv.addLeft j).tsum_eq A
  have row (x : ℝ) : (∫⁻ u, ‖g (x+u)‖ₑ ∂μ)≤K := by
    let j := ⌊x⌋
    have hx : x∈Ico (j:ℝ) (j+1) := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
    calc
      _ ≤ (∑' k : ℤ, (A (j+k)+A ((j+1)+k)))*M := by
        apply cellIntegral_le _ hμ
        intro k u hu
        rw [←ofReal_norm_eq_enorm]
        rcases adjacent_cells hx hu with h|h
        · exact (ENNReal.ofReal_le_ofReal (hb _ _ h)).trans (le_add_right (le_refl _))
        · rw [show j+k+1 = (j+1)+k by ring] at h
          exact (ENNReal.ofReal_le_ofReal (hb _ _ h)).trans (le_add_left (le_refl _))
      _ = K := by simp only [ENNReal.tsum_add,sh,K]
  have hmeas : Measurable (fun z : ℝ×ℝ => conj (g z.1)*g (z.1+z.2)) :=
    (Complex.continuous_conj.measurable.comp (hc.comp measurable_fst)).mul (hc.comp (measurable_fst.add measurable_snd))
  refine ⟨hmeas.aestronglyMeasurable,?_⟩
  change (∫⁻ z : ℝ×ℝ, ‖conj (g z.1)*g (z.1+z.2)‖ₑ ∂volume.prod μ)<∞
  rw [lintegral_prod _ hmeas.enorm.aemeasurable]
  simp only [enorm_mul,RCLike.enorm_conj]
  calc
    _ ≤ ∫⁻ x, ‖g x‖ₑ*K := by
      apply lintegral_mono
      intro x
      have hr : Measurable (fun u : ℝ => ‖g (x+u)‖ₑ) := (hc.comp (measurable_const.add measurable_id)).enorm
      dsimp only
      rw [lintegral_const_mul _ hr]
      exact mul_le_mul_right (row x) _
    _ < ∞ := by
      rw [lintegral_mul_const _ (hc.enorm)]
      exact ENNReal.mul_lt_top hg.hasFiniteIntegral hK

theorem autocorrelation_cellEnvelope {g : ℝ → ℂ} (he : HasCellEnvelope g) :
    HasCellEnvelope (autocorrelation g) := by
  obtain ⟨W,hs,hn,hb⟩ := he
  let A (j : ℤ) := ENNReal.ofReal (W j)
  let B (k : ℤ) := ∑' j : ℤ, A j * (A (j+k)+A ((j+1)+k))
  have hA : (∑' j, A j)<∞ := by dsimp [A];rw [←ENNReal.ofReal_tsum_of_nonneg hn hs];exact ENNReal.ofReal_lt_top
  have sh (j : ℤ) : (∑' k, A (j+k))=∑' k,A k := (Equiv.addLeft j).tsum_eq A
  have hB : (∑' k, B k)<∞ := by
    dsimp only [B]
    rw [ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left,ENNReal.tsum_add,sh,ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top hA (ENNReal.add_lt_top.mpr ⟨hA,hA⟩)
  refine ⟨fun k => (B k).toReal,ENNReal.summable_toReal hB.ne,fun _ => ENNReal.toReal_nonneg,?_⟩
  intro k u hu
  have hk : B k ≠ ∞ := (lt_of_le_of_lt (ENNReal.le_tsum k) hB).ne
  have h : ‖autocorrelation g u‖ₑ ≤ B k := by
    apply (enorm_integral_le_lintegral_enorm _).trans
    simp only [enorm_mul,RCLike.enorm_conj]
    rw [←mul_one (B k)]
    apply cellIntegral_le (A:=fun j => A j*(A (j+k)+A ((j+1)+k))) _ (fun j => by simp [Real.volume_Ico])
    intro j x hx
    -- The two possible destination cells are adjacent.
    apply mul_le_mul' ?_ ?_
    · rw [←ofReal_norm_eq_enorm];exact ENNReal.ofReal_le_ofReal (hb _ _ hx)
    · rw [←ofReal_norm_eq_enorm]
      rcases adjacent_cells hx hu with h|h
      · exact (ENNReal.ofReal_le_ofReal (hb _ _ h)).trans (le_add_right (le_refl _))
      · rw [show j+k+1=(j+1)+k by ring] at h
        exact (ENNReal.ofReal_le_ofReal (hb _ _ h)).trans (le_add_left (le_refl _))
  simpa only [←ofReal_norm_eq_enorm,ENNReal.toReal_ofReal (norm_nonneg _)] using! ENNReal.toReal_mono hk h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem integrable_pairWindow (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {g : ℝ → ℂ} (hc : Measurable g) (hg : Integrable g) (he : HasCellEnvelope g) :
    Integrable (fun z : ℝ×ℝ => conj (g z.1)*g (z.1+z.2)) (volume.prod (reducedPairMeasure P X)) := by
  letI := finiteOnCompacts_reducedPairMeasure hX hm
  obtain ⟨M,hM,hμ⟩ := uniform_reducedPair_cells hX hs hm
  exact integrable_window_product hc hg he hM hμ

theorem ae_summable_window (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {g : ℝ → ℂ} (hc : Measurable g) (hg : Integrable g) (he : HasCellEnvelope g) :
    ∀ᵐ ω ∂P, Summable (fun l : (X ω).Label => ‖g l.1‖) := by
  let g₂ := fun z : ℝ×ℝ => conj (g z.1)*g (z.1+z.2)
  have hi : Integrable g₂ (rawAnchorLaw P X) := by
    rw [rawAnchorLaw_eq_prod hX hs hm];exact integrable_pairWindow hX hs hm hc hg he
  have hgm : Measurable g₂ := (Complex.continuous_conj.measurable.comp (hc.comp measurable_fst)).mul (hc.comp (measurable_fst.add measurable_snd))
  let S (ω : Ω) := ∑' l : (X ω).Label, ‖g l.1‖ₑ
  have hmS : Measurable S := Config.measurable_label_sum X hX (f:= fun z => ‖g z.2.1‖ₑ) ((hc.comp (measurable_fst.comp measurable_snd)).enorm)
  have ht : (∫⁻ ω, S ω*S ω ∂P)<∞ := by
    have H := lintegral_rawAnchorLaw (P:=P) hX hgm.enorm
    change (∫⁻ z, ‖g₂ z‖ₑ ∂rawAnchorLaw P X) = _ at H
    simp only [g₂,add_sub_cancel,enorm_mul,RCLike.enorm_conj,ENNReal.tsum_prod',
      ENNReal.tsum_mul_left,ENNReal.tsum_mul_right] at H
    have hh : (∫⁻ z, ‖g₂ z‖ₑ ∂rawAnchorLaw P X)<∞ := hi.hasFiniteIntegral
    simp only [g₂,enorm_mul,RCLike.enorm_conj] at hh
    exact H ▸ hh
  filter_upwards [ae_lt_top (hmS.mul hmS) ht.ne] with ω hω
  have hn : S ω ≠ ∞ := by intro h; simp [h] at hω
  simpa only [←ofReal_norm_eq_enorm,ENNReal.toReal_ofReal (norm_nonneg _)] using! ENNReal.summable_toReal hn

theorem window_square_pairing (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {g : ℝ → ℂ} (hc : Continuous g) (hg : Integrable g) (he : HasCellEnvelope g)
    (hf : HasCompactSupport (𝓕 g)) :
    (∫ ω, ‖∑' l : (X ω).Label, g l.1‖^2 ∂P) =
      pairing (reducedPairMeasure P X) (fun ξ => ‖𝓕 g ξ‖^2) := by
  have hwin := integrable_pairWindow hX hs hm hc.measurable hg he
  have hwa := weighted_ordinary_anchor hX hs hm g (fun _ => 1) (by simpa only [mul_one] using! hwin)
  simp only [mul_one,←fourier_autocorrelation hc hg (continuous_transform_integrable_of_compact hg hf)] at hwa
  have heq : (fun ω => ∑' l : (X ω).Label×(X ω).Label, conj (g l.1.1)*g l.2.1) =ᵐ[P]
      (fun ω => ((‖∑' l : (X ω).Label, g l.1‖^2:ℝ):ℂ)) := by
    filter_upwards [ae_summable_window hX hs hm hc.measurable hg he] with ω h
    have hh : Summable (fun l : (X ω).Label => ‖conj (g l.1)‖) := by simpa using! h
    rw [←tsum_mul_tsum_of_summable_norm hh h,←Complex.conj_tsum,Complex.ofReal_pow,←Complex.mul_conj']
    ring
  rw [integral_congr_ae heq,integral_complex_ofReal] at hwa
  exact congrArg Complex.re hwa

#print axioms integrable_window_product
#print axioms ae_summable_window
#print axioms window_square_pairing
end Work2.W8
