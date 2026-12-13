module

public import Work2.PairReference
public import Work2.Cardinal
public import Work2.Dilate
public import Work2.Bump
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Real-line spectral construction of the regularized cardinal tests. -/

noncomputable section
open MeasureTheory SchwartzMap Set Filter
open scoped FourierTransform ContDiff
namespace Work2

private abbrev boxμ : Measure ℝ := volume.restrict (Ioc (-(1/2):ℝ) (1/2))

private def amp (j : ℤ) (u : ℝ) : ℂ := modulation u (-j) + modulation u (-j-1)

private lemma amp_continuous (j : ℤ) : Continuous (amp j) := by unfold amp modulation; fun_prop

private lemma amp_bound (j : ℤ) (u : ℝ) : ‖amp j u‖ ≤ 2 :=
  (norm_add_le _ _).trans (by norm_num)

private lemma ae_boxμ : ∀ᵐ u ∂boxμ, |u| ≤ 1/2 :=
  (ae_restrict_mem (μ := (volume:Measure ℝ)) (measurableSet_Ioc : MeasurableSet (Ioc (-(1/2):ℝ) (1/2)))).mono
    (fun _ h => abs_le.mpr ⟨h.1.le, h.2⟩)

private lemma modulation_add (u x y : ℝ) : modulation u x * modulation u y = modulation u (x+y) := by
  unfold modulation
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private theorem cardinal_synthesis (j : ℤ) (r x : ℝ) : (adjacentCardinal j (r*x) : ℂ) =
    ∫ u, amp j u * modulation (2*r*u) x ∂boxμ := by
  have he (u : ℝ) : modulation (2*r*u) x = modulation u (2*(r*x)) := by
    unfold modulation; congr 1; push_cast; ring
  have hi (a : ℝ) : Integrable (fun u => modulation u a) boxμ :=
    (integrable_const (1:ℝ)).mono' (by apply Measurable.aestronglyMeasurable; unfold modulation; fun_prop)
      (ae_of_all _ (fun u => (norm_modulation _ _).le))
  simp_rw [he, amp, add_mul, modulation_add]
  rw [integral_add (hi _) (hi _), box_modulation, box_modulation]
  simp only [adjacentCardinal, Complex.ofReal_add]
  congr 2 <;> ring

/-- Bounded derivatives of all orders from the bounded box frequencies. -/
theorem temperate_adjacentCardinal (j : ℤ) (r : ℝ) :
    Function.HasTemperateGrowth (fun x : ℝ => (adjacentCardinal j (r*x) : ℂ)) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (-(2*r)) • ContinuousLinearMap.mul ℝ ℝ
  have hrep : (fun x : ℝ => (adjacentCardinal j (r*x) : ℂ)) =
      VectorFourier.fourierIntegral 𝐞 boxμ L.toLinearMap₁₂ (amp j) := by
    funext x
    rw [cardinal_synthesis]
    apply integral_congr_ae
    apply ae_of_all
    intro u
    change amp j u * modulation (2*r*u) x = 𝐞 (-(L u x)) • amp j u
    rw [Circle.smul_def, Real.fourierChar_apply, mul_comm]
    unfold modulation L
    congr 2
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
    push_cast; ring
  rw [hrep]
  have hm (k : ℕ) : Integrable (fun u => ‖u‖^k * ‖amp j u‖) boxμ := by
    apply (integrable_const (μ := boxμ) (((1/2:ℝ)^k)*2)).mono'
    · exact (((continuous_norm.pow k).mul (amp_continuous j).norm).aestronglyMeasurable)
    · filter_upwards [ae_boxμ] with u hu
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu k) (amp_bound _ _) (norm_nonneg _) (by positivity)
  have hfm := (amp_continuous j).aestronglyMeasurable (μ := boxμ)
  refine ⟨VectorFourier.contDiff_fourierIntegral L (fun i _ => hm i), ?_⟩
  intro k
  let p := fun v => VectorFourier.fourierPowSMulRight L (amp j) v k
  refine ⟨0, (∫ v, ‖p v‖ ∂boxμ), fun x => ?_⟩
  rw [VectorFourier.iteratedFDeriv_fourierIntegral (N := (⊤ : ℕ∞)) L
    (fun i _ => hm i) hfm (le_top : (k : ℕ∞) ≤ ⊤), pow_zero, mul_one]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ p x

abbrev scaleTest (ε : ℝ) (hε : 0<ε) := dilateSchwartz bandCutoff ε hε

private lemma scaleTest_apply (ε : ℝ) (hε : 0<ε) (x : ℝ) : scaleTest ε hε x = bandCutoff (ε*x) :=
  dilateSchwartz_apply _ _ _ _

def cardinalTest (j : ℤ) (r ε : ℝ) (hε : 0<ε) : SchwartzMap ℝ ℂ :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (temperate_adjacentCardinal j r) (scaleTest ε hε)

theorem cardinalTest_apply (j : ℤ) (r ε : ℝ) (hε : 0<ε) (x : ℝ) :
    cardinalTest j r ε hε x = (adjacentCardinal j (r*x) : ℂ) * bandCutoff (ε*x) := by
  change scaleTest ε hε x * _ = _
  rw [scaleTest_apply, mul_comm]

private theorem cardinalTest_fourier (j : ℤ) (r ε : ℝ) (hε : 0<ε) (ξ : ℝ) :
    fourierTransformCLM ℝ (cardinalTest j r ε hε) ξ =
      ∫ u, amp j u * fourierTransformCLM ℝ (scaleTest ε hε) (ξ-2*r*u) ∂boxμ := by
  let χ := scaleTest ε hε
  let ph (ξ x : ℝ) := Complex.exp (((-2*Real.pi*x*ξ:ℝ):ℂ)*Complex.I)
  have hph (u x : ℝ) : modulation (2*r*u) x * ph ξ x = ph (ξ-2*r*u) x := by
    unfold modulation ph
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hmeas : Measurable (fun z : ℝ × ℝ => amp j z.2 * modulation (2*r*z.2) z.1 * χ z.1 * ph ξ z.1) := by
    dsimp [amp, modulation, ph]; fun_prop
  have hi : Integrable (Function.uncurry (fun x u : ℝ => amp j u * modulation (2*r*u) x * χ x * ph ξ x))
      (volume.prod boxμ) := by
    have ha : Integrable (amp j) boxμ := (integrable_const (2:ℝ)).mono'
      (amp_continuous j).aestronglyMeasurable (ae_of_all _ (fun u => amp_bound j u))
    apply (χ.integrable.norm.mul_prod ha.norm).mono' hmeas.aestronglyMeasurable
    refine ae_of_all _ (fun z => ?_)
    change ‖amp j z.2 * modulation (2*r*z.2) z.1 * χ z.1 * ph ξ z.1‖ ≤ ‖χ z.1‖*‖amp j z.2‖
    have hone : ‖ph ξ z.1‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    simp only [norm_mul, norm_modulation, hone, mul_one]
    rw [mul_comm]
  rw [fourierTransformCLM_apply, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  change (∫ x, ph ξ x * cardinalTest j r ε hε x) = _
  simp_rw [cardinalTest_apply, cardinal_synthesis, ← scaleTest_apply ε hε]
  have he (x : ℝ) : ph ξ x * ((∫ u, amp j u * modulation (2*r*u) x ∂boxμ) * χ x) =
      ∫ u, amp j u * modulation (2*r*u) x * χ x * ph ξ x ∂boxμ := by
    simp only [integral_mul_const]; ring
  simp_rw [show scaleTest ε hε = χ from rfl, he]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  change (∫ x, amp j u * modulation (2*r*u) x * χ x * ph ξ x) = amp j u * fourierTransformCLM ℝ χ (ξ-2*r*u)
  rw [fourierTransformCLM_apply, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change amp j u * modulation (2*r*u) x * χ x * ph ξ x = amp j u * (ph (ξ-2*r*u) x * χ x)
  rw [← hph u x]; ring

theorem cardinalTest_band (j : ℤ) (r ε : ℝ) (hr : 0≤r) (hε : 0<ε) :
    tsupport (fourierTransformCLM ℝ (cardinalTest j r ε hε)) ⊆ Icc (-(r+ε)) (r+ε) := by
  apply closure_minimal _ isClosed_Icc
  intro ξ hx
  by_contra hn
  apply hx
  rw [cardinalTest_fourier]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_boxμ] with u hu
  rw [fourier_dilateSchwartz]
  have hnot : (ξ-2*r*u)/ε ∉ tsupport (fourierTransformCLM ℝ bandCutoff) := by
    intro hm
    obtain ⟨hl,hh⟩ := bandCutoff_support hm
    have hl' := (le_div_iff₀ hε).mp hl
    have hh' := (div_le_iff₀ hε).mp hh
    obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
    exact hn ⟨by nlinarith [mul_nonneg hr (sub_nonneg.mpr hu₁)],
      by nlinarith [mul_nonneg hr (sub_nonneg.mpr hu₂)]⟩
  simp only [image_eq_zero_of_notMem_tsupport hnot, smul_zero, mul_zero, Pi.zero_apply]

#print axioms cardinalTest_band

#print axioms temperate_adjacentCardinal
#print axioms cardinalTest_apply
end Work2
