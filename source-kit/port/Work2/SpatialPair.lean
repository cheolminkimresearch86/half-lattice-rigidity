module

public import Work2.SquareTransfer
public import Work2.FourLabelChart

@[expose] public section

/-! The spatially normalized pair statistic and its eventual first moment.
The zero extension at nonpositive scales only totalizes the parameter. -/
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform Topology
namespace Work2

def spatialPair (w f : SchwartzMap ℝ ℂ) (L : ℝ) (C : Model.Config) : ℂ :=
  if hL : 0<L then C.factorialSum (pairTestAt w f L hL) / (L:ℂ) else 0

def pairReferenceValue (f : SchwartzMap ℝ ℂ) : ℝ :=
  ∫ u, (f u).re * (1 - sineKernel u ^ 2)

private theorem scaled_anchor_band (w : SchwartzMap ℝ ℂ) {B L : ℝ} (hL : 0<L)
    (hw : tsupport (𝓕 (w : ℝ → ℂ)) ⊆ Icc (-B) B) :
    tsupport (𝓕 (dilateSchwartz w L⁻¹ (inv_pos.mpr hL) : ℝ → ℂ)) ⊆ Icc (-(B/L)) (B/L) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have hval : 𝓕 (w : ℝ → ℂ) (t/L⁻¹) ≠ 0 := by
    intro hz
    apply ht
    change SchwartzMap.fourierTransformCLM ℝ (dilateSchwartz w L⁻¹ _) t = 0
    rw [fourier_dilateSchwartz]
    change _ • 𝓕 (w : ℝ → ℂ) (t/L⁻¹) = 0
    rw [hz, smul_zero]
  have hz := hw (subset_tsupport _ hval)
  change -(B/L) ≤ t ∧ t ≤ B/L
  rw [← neg_div, div_le_iff₀ hL, le_div_iff₀ hL]
  simpa [div_eq_mul_inv] using hz

private theorem scaled_anchor_integral (w : SchwartzMap ℝ ℂ) {L : ℝ} (hL : 0<L)
    (hw : (∫ x, w x) = 1) :
    (∫ x, dilateSchwartz w L⁻¹ (inv_pos.mpr hL) x) = (L:ℂ) := by
  simp only [dilateSchwartz_apply, Measure.integral_comp_mul_left,inv_inv,abs_of_pos hL,hw]
  simp

theorem spatialPair_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Model.Config}
    (h2 : Model.Matches P X 2) (w f : SchwartzMap ℝ ℂ) {b B L : ℝ}
    (hL : 0<L) (hband : 2*b+B/L < 2)
    (hw : tsupport (𝓕 (w : ℝ → ℂ)) ⊆ Icc (-B) B) (hf : tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Icc (-b) b)
    (hw₁ : (∫ x, w x) = 1) :
    (∫ ω, spatialPair w f L (X ω) ∂P) =
      ∫ u, f u * ((1-sineKernel u^2:ℝ):ℂ) := by
  have had : Model.StrictTest (pairTestAt w f L hL) :=
    Model.strict_anchoredPair _ _ (scaled_anchor_band w hL hw) hf (by linarith)
  simp only [spatialPair, dif_pos hL, integral_div]
  rw [h2 _ had, pairTestAt, Model.reference_anchoredPair, scaled_anchor_integral w hL hw₁]
  field_simp [(Complex.ofReal_ne_zero.mpr hL.ne')]

theorem eventual_pair_bands {b : ℝ} (hb : b < 1/2) (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, 0<L ∧ 2*b+B/L<2 ∧ 4*b+2*B/L<2 := by
  have ht : Tendsto (fun L : ℝ => (2*B)/L) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  filter_upwards [eventually_gt_atTop (0:ℝ),
    ht.eventually_lt_const (show 0 < 2-4*b by linarith)] with L hL h
  exact ⟨hL, by linarith [show 2*B/L = 2*(B/L) by ring], by linarith⟩

theorem spatialPair_real (w f : SchwartzMap ℝ ℂ) (hw : ∀ x, star (w x) = w x)
    (hf : ∀ x, star (f x) = f x) (L : ℝ) (C : Model.Config) :
    ((spatialPair w f L C).re : ℂ) = spatialPair w f L C := by
  apply Complex.conj_eq_iff_re.mp
  by_cases hL : 0<L
  · simp only [spatialPair, dif_pos hL, map_div₀,Complex.conj_ofReal]
    congr 1
    unfold Model.Config.factorialSum
    rw [← Complex.star_def, tsum_star]
    apply tsum_congr
    intro l
    simp [hw,hf]
  · simp [spatialPair,hL]

theorem four_label_diagram_limit (w f : SchwartzMap ℝ ℂ) (hw : ∀ x, star (w x) = w x)
    (hf : ∀ x, star (f x) = f x) (hw₁ : (∫ x, w x) = 1) :
    Tendsto (fun L : ℝ => (∫ x,
      diagramWeight .disjoint L w f x * (Model.sineDensity x : ℂ)) / (L:ℂ)^2)
      atTop (𝓝 ((pairReferenceValue f : ℂ)^2)) := by
  have hwr := fun x => Complex.conj_eq_iff_re.mp (hw x)
  have hfr := fun x => Complex.conj_eq_iff_re.mp (hf x)
  have hwr₁ : (∫ t, (w t).re) = 1 := by
    change (∫ t, RCLike.re (w t)) = 1
    rw [integral_re w.integrable,hw₁]
    rfl
  have hiw : Integrable (fun t => (w t).re) := w.integrable.re
  have hif : Integrable (fun t => (f t).re) := f.integrable.re
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (four_label_original_integral_limit hiw hif hwr₁)
  rw [← Complex.ofReal_pow]
  apply h.congr
  intro L
  simp only [Function.comp_apply,Complex.ofReal_div, Complex.ofReal_pow, ← integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [Complex.ofReal_mul,hwr,hfr]
  change _ = w (x 0/L)*f (x 1-x 0)*w (x 2/L)*f (x 3-x 2)*(Model.sineDensity x:ℂ)
  ring

#print axioms spatialPair_mean
#print axioms spatialPair_real
#print axioms eventual_pair_bands
#print axioms four_label_diagram_limit
end Work2
