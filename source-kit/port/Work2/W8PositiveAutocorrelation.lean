module

public import Work2.W8PositiveSine
public import Work2.W8PositiveProcess

@[expose] public section

/-! Fourier inversion and ordinary two-label statistics for complex windows. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform ComplexConjugate Topology
namespace Work2.W8
open Model

theorem char_conj (ξ x : ℝ) : conj (modulation ξ x) = modulation ξ (-x) := by
  simpa only [modulation_zero_arg,mul_one,zero_sub] using! modulation_product ξ x 0

theorem char_add (ξ x u : ℝ) : modulation ξ (x+u) = modulation ξ x * modulation ξ u := by
  unfold modulation
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem inverseWeight_neg (b : ℝ → ℝ) (u : ℝ) : inverseWeight b (-u) = conj (inverseWeight b u) := by
  simp only [inverseWeight,←integral_conj,map_mul,Complex.conj_ofReal,char_conj]

theorem pairing_reflected (μ : Measure ℝ) {b : ℝ → ℝ} (hb : Integrable b) :
    pairing μ (fun ξ => b (-ξ)) = pairing μ b := by
  simp only [pairing,inverseWeight_reflect hb,inverseWeight_neg,integral_conj,Complex.conj_re]

theorem fourier_wave (g : ℝ → ℂ) (ξ : ℝ) :
    𝓕 g ξ = ∫ x, g x * modulation ξ (-x) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,mul_comm]
  congr 1
  unfold modulation
  congr 2
  push_cast
  ring

theorem fourierInv_wave (g : ℝ → ℂ) (u : ℝ) :
    𝓕⁻ g u = ∫ ξ, g ξ * modulation ξ u := by
  rw [Real.fourierInv_eq_fourier_neg,fourier_wave]
  apply integral_congr_ae
  filter_upwards with ξ
  congr 1
  unfold modulation
  congr 2
  push_cast
  ring

theorem continuous_fourier_wave {g : ℝ → ℂ} (hg : Integrable g) : Continuous (𝓕 g) := by
  rw [show 𝓕 g = fun ξ => ∫ x, g x * modulation ξ (-x) from funext (fourier_wave g)]
  apply continuous_of_dominated (bound:=fun x => ‖g x‖)
  · intro ξ
    exact hg.aestronglyMeasurable.mul (show Continuous (fun x : ℝ => modulation ξ (-x)) by unfold modulation;fun_prop).aestronglyMeasurable
  · intro ξ; exact ae_of_all _ (fun x => by simp)
  · exact hg.norm
  · apply ae_of_all
    intro x
    unfold modulation
    fun_prop

def autocorrelation (g : ℝ → ℂ) (u : ℝ) := ∫ x, conj (g x) * g (x+u)

theorem fourier_autocorrelation {g : ℝ → ℂ} (hc : Continuous g) (hg : Integrable g)
    (hf : Integrable (𝓕 g)) (u : ℝ) :
    inverseWeight (fun ξ => ‖𝓕 g ξ‖^2) u = autocorrelation g u := by
  let G (x ξ : ℝ) := conj (g x) * (𝓕 g ξ * modulation ξ (x+u))
  have hcF := continuous_fourier_wave hg
  have hG : Integrable (Function.uncurry G) (volume.prod volume) := by
    apply (hg.norm.mul_prod hf.norm).mono'
    · apply Continuous.aestronglyMeasurable
      unfold Function.uncurry G modulation
      apply Continuous.mul (Complex.continuous_conj.comp (hc.comp continuous_fst))
      fun_prop
    · exact ae_of_all _ (fun z => by simp [Function.uncurry,G])
  have hx (x : ℝ) : (∫ ξ, G x ξ) = conj (g x)*g (x+u) := by
    simp only [G,integral_const_mul,←fourierInv_wave,hc.fourierInv_fourier_eq hg hf]
  have hξ (ξ : ℝ) : (∫ x, G x ξ) = ((‖𝓕 g ξ‖^2:ℝ):ℂ)*modulation ξ u := by
    have he (x : ℝ) : G x ξ = conj (g x * modulation ξ (-x))*(𝓕 g ξ*modulation ξ u) := by
      simp only [G,char_add,map_mul,char_conj,neg_neg]
      ring
    simp_rw [he,integral_mul_const,integral_conj,←fourier_wave]
    rw [Complex.ofReal_pow,←Complex.mul_conj']
    ring
  simp only [inverseWeight,autocorrelation,←hx,←hξ]
  exact (integral_integral_swap hG).symm

theorem continuous_transform_integrable_of_compact {g : ℝ → ℂ} (hg : Integrable g)
    (hs : HasCompactSupport (𝓕 g)) : Integrable (𝓕 g) :=
  (continuous_fourier_wave hg).integrable_of_hasCompactSupport hs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem weighted_ordinary_anchor (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    (g f : ℝ → ℂ)
    (h : Integrable (fun z : ℝ×ℝ => conj (g z.1)*g (z.1+z.2)*f z.2) (volume.prod (reducedPairMeasure P X))) :
    (∫ ω, ∑' l : (X ω).Label×(X ω).Label, conj (g l.1.1)*g l.2.1*f (l.2.1-l.1.1) ∂P) =
      ∫ u, autocorrelation g u * f u ∂reducedPairMeasure P X := by
  let g₂ := fun z : ℝ×ℝ => conj (g z.1)*g (z.1+z.2)*f z.2
  letI := finiteOnCompacts_reducedPairMeasure hX hm
  have hi : Integrable g₂ (rawAnchorLaw P X) := by rw [rawAnchorLaw_eq_prod hX hs hm];exact h
  have H := integral_rawAnchorLaw hX hi
  rw [rawAnchorLaw_eq_prod hX hs hm,integral_prod_symm _ h] at H
  simpa only [g₂,add_sub_cancel,integral_mul_const,autocorrelation] using! H.symm

#print axioms pairing_reflected
#print axioms fourier_autocorrelation
#print axioms weighted_ordinary_anchor
end Work2.W8
