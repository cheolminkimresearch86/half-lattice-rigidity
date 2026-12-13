module

public import Work2.W8SpecifiedBump
public import Work2.W8ExactPairing
public import Work2.W8NyquistCentral
public import Work2.W8AnchorIntensity
public import Work2.QuantitativeTarget

@[expose] public section

/-! One strict anchored pair test for the central frequency tolerance.
The residual ordinary diagonal is the intensity error. -/
noncomputable section
open Set MeasureTheory Filter SchwartzMap
open scoped ENNReal FourierTransform ContDiff
namespace Work2.W8
open Model Cutoffs

def centralError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Config)
    (F : SchwartzMap (Coordinates 2) ℂ) :=
  ‖(∫ z, (X z).factorialSum F ∂P) - ∫ x, F x*(sineDensity x : ℂ)‖

def centralPhysical (t : ℝ) (ht : 0<t) := physicalTest (paperKernel (t/4) (by positivity))
  (paperKernel_smooth (by positivity)) (1-5*t/4)

private theorem central_inverse {t : ℝ} (ht : 0<t) : inverseWeight (centralWeight t ht)=centralPhysical t ht :=
  inverse_to_physical _ _ _

private theorem central_band {t : ℝ} (ht : 0<t) :
    tsupport (𝓕 ((centralPhysical t ht) : ℝ → ℂ)) ⊆ Icc (-(1-t)) (1-t) := by
  apply (physicalTest_band _ _ _).trans;apply Icc_subset_Icc <;> linarith

theorem central_match_exact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Config} (hX : Measurable X) (hs : Stationary P X) (hu : UnitIntensity P X)
    (hm : LocalMoment P X 2) (h₂ : Matches P X 2) {t : ℝ} (ht : 0<t) :
    pairing (reducedPairMeasure P X) (centralWeight t ht)=sinePairing (centralWeight t ht) :=
  raw_match_strict hX hs hu hm h₂ _ _ (central_inverse ht) (by linarith : 1-t<1) (central_band ht)

theorem central_prescribed {t : ℝ} (ht : 0<t) (hsz : t≤1/16) :
    let F := anchoredPair (Cutoffs.paperAnchor t ht) (centralPhysical t ht)
    StrictTest F ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Config}
        (_ : Measurable X) (_ : Stationary P X) (_ : LocalMoment P X 2),
      centralError P X F ≤ t/200 →
      |(processIntensity P X).toReal-1|≤t/400 →
      |pairing (reducedPairMeasure P X) (centralWeight t ht)-sinePairing (centralWeight t ht)|≤t/100 := by
  let f := centralPhysical t ht
  let w := Cutoffs.paperAnchor t ht
  have hw := Cutoffs.paperAnchor_integral ht
  have hf := central_band ht
  have hF := strict_anchoredPair w f (Cutoffs.paperAnchor_band ht) hf (by linarith : t+2*(1-t)<2)
  refine ⟨hF,?_⟩
  intro Ω _ P _ X hX hs hm htest hlam
  unfold centralError at htest
  let κ := factorialPairReduced P X
  let m := (processIntensity P X).toReal
  have hi := integrable_schwartz_factorial hX hs hm f
  have ha := factorial_pair_anchor hX hs hm w.integrable hi
  have he : (anchoredPair w f : Coordinates 2 → ℂ) = fun x => w (x 0)*f (x 1-x 0) := funext (anchoredPair_apply w f)
  have hR := reference_anchoredPair w f
  change (∫x,w x)=1 at hw
  rw [hw,one_mul] at ha hR
  rw [hR,he,ha] at htest
  have h0 : ‖f 0‖≤2 := by
    change ‖physicalTest _ _ _ 0‖≤2
    rw [physicalTest_apply,inverse_zero,integral_complex_ofReal,window_integral _ _ (by linarith),
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)];linarith
  have hi' : Integrable f (processIntensity P X • Measure.dirac 0) :=
    (integrable_dirac (by finiteness)).smul_measure (processIntensity_ne_top (hm.lower hX (by decide)))
  have ht' := Complex.abs_re_le_norm ((∫u,f u ∂κ)-(∫u,f u*(1-(sineKernel u:ℂ)^2)))
  have hz : |(m-1)*(f 0).re|≤t/200 := by
    rw [abs_mul]
    exact (mul_le_mul hlam ((Complex.abs_re_le_norm _).trans h0) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  unfold pairing sinePairing
  rw [central_inverse ht,reducedPairMeasure_diagonal hX,integral_add_measure hi hi',
    integral_smul_measure,integral_dirac,Complex.real_smul]
  change |((∫u,f u ∂κ)+(m:ℂ)*f 0).re-(f 0+(∫u,f u*(1-(sineKernel u:ℂ)^2))).re| ≤ _
  simp only [Complex.add_re,Complex.re_ofReal_mul] 
  have hb : |(∫u,f u ∂κ).re-(∫u,f u*(1-(sineKernel u:ℂ)^2)).re| ≤ t/200 := by
    apply (Complex.abs_re_le_norm ((∫u,f u ∂κ)-(∫u,f u*(1-(sineKernel u:ℂ)^2)))).trans
    simpa only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow] using! htest
  apply (abs_le.mpr ?_)
  constructor <;> nlinarith [(abs_le.mp hb).1,(abs_le.mp hb).2,(abs_le.mp hz).1,(abs_le.mp hz).2]

theorem central_finite_test {t : ℝ} (ht : 0<t) (hsz : t≤1/16) :
    ∃ F : SchwartzMap (Coordinates 2) ℂ, StrictTest F ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Config}
        (_ : Measurable X) (_ : Stationary P X) (_ : LocalMoment P X 2),
      centralError P X F ≤ t/200 →
      |(processIntensity P X).toReal-1|≤t/400 →
      |pairing (reducedPairMeasure P X) (centralWeight t ht)-sinePairing (centralWeight t ht)|≤t/100 := by
  exact ⟨_,central_prescribed ht hsz⟩

#print axioms central_match_exact
#print axioms central_finite_test
end Work2.W8
