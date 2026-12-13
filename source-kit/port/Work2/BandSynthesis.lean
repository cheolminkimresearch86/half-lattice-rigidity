module

public import Work2.Model
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-! A compact spectral family may be multiplied by an L¹ spatial cutoff:
its Fourier transform is the average of translates of the cutoff transform.
The statement uses exactly the paper's Fourier convention through Model.fourier. -/

open MeasureTheory Set
namespace Work2

noncomputable def coordinateWave {n : ℕ} (u x : Model.Coordinates n) : ℂ :=
  Complex.exp ((((2 * Real.pi * ∑ i, x i*u i : ℝ) : ℂ)) * Complex.I)

@[simp] theorem norm_coordinateWave {n : ℕ} (u x : Model.Coordinates n) :
    ‖coordinateWave u x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[fun_prop] theorem continuous_coordinateWave {n : ℕ} :
    Continuous (fun p : Model.Coordinates n × Model.Coordinates n => coordinateWave p.1 p.2) := by
  unfold coordinateWave
  fun_prop

private theorem wave_mul_fourierPhase {n : ℕ} (u ξ x : Model.Coordinates n) :
    coordinateWave u x * Complex.exp (((-2 * Real.pi * ∑ i, x i * ξ i : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-2 * Real.pi * ∑ i, x i * (ξ-u) i : ℝ) : ℂ) * Complex.I) := by
  unfold coordinateWave
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  congr 3
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

theorem fourier_of_spectral_cutoff {n : ℕ} {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [SFinite μ] {u : T → Model.Coordinates n} (hu : Measurable u)
    {a : T → ℂ} (ha : Measurable a) (hia : Integrable a μ)
    {χ : Model.Coordinates n → ℂ} (hχ : Measurable χ) (hiχ : Integrable χ)
    (ξ : Model.Coordinates n) :
    Model.fourier (fun x => (∫ t, a t * coordinateWave (u t) x ∂μ) * χ x) ξ =
      ∫ t, a t * Model.fourier χ (ξ-u t) ∂μ := by
  let ph := fun (η x : Model.Coordinates n) =>
    Complex.exp (((-2 * Real.pi * ∑ i, x i * η i : ℝ) : ℂ) * Complex.I)
  have hmeas : Measurable (fun p : Model.Coordinates n × T =>
      (a p.2 * coordinateWave (u p.2) p.1 * χ p.1) * ph ξ p.1) := by
    have hw := continuous_coordinateWave.measurable.comp ((hu.comp measurable_snd).prodMk measurable_fst)
    change Measurable (fun p : Model.Coordinates n × T =>
      (a p.2 * coordinateWave (u p.2) p.1 * χ p.1) * ph ξ p.1)
    apply Measurable.mul
    · exact (((ha.comp measurable_snd).mul hw).mul (hχ.comp measurable_fst))
    · dsimp [ph]; fun_prop
  have hint : Integrable (Function.uncurry (fun (x : Model.Coordinates n) (t : T) =>
      a t * coordinateWave (u t) x * χ x * ph ξ x)) (volume.prod μ) := by
    apply (hiχ.norm.mul_prod hia.norm).mono' hmeas.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    rintro ⟨x,t⟩
    change ‖a t * coordinateWave (u t) x * χ x * ph ξ x‖ ≤ ‖χ x‖ * ‖a t‖
    have hph : ‖ph ξ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, norm_mul, hph, norm_coordinateWave, mul_one, mul_one, mul_comm]
  unfold Model.fourier
  change (∫ x, ((∫ t, a t * coordinateWave (u t) x ∂μ) * χ x) * ph ξ x) =
    ∫ t, a t * (∫ x, χ x * ph (ξ-u t) x) ∂μ
  simp_rw [← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap hint]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (a t * coordinateWave (u t) x * χ x) * ph ξ x = a t * (χ x * ph (ξ-u t) x)
  calc
    _ = a t * (χ x * (coordinateWave (u t) x * ph ξ x)) := by ring
    _ = _ := by rw [show coordinateWave (u t) x * ph ξ x = ph (ξ-u t) x from wave_mul_fourierPhase _ _ _]

/-- Closed-support inclusion under synthesis. The extra bandwidth is exactly
the Minkowski sum of the frequency sets; no openness is lost by taking tsupport. -/
theorem tsupport_spectral_cutoff_subset {n : ℕ} {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [SFinite μ] {u : T → Model.Coordinates n} (hu : Measurable u)
    {a : T → ℂ} (ha : Measurable a) (hia : Integrable a μ)
    {χ : Model.Coordinates n → ℂ} (hχ : Measurable χ) (hiχ : Integrable χ)
    {K : Set (Model.Coordinates n)} (hK : IsClosed K)
    (hfreq : ∀ᵐ t ∂μ, ∀ η ∈ tsupport (Model.fourier χ), u t + η ∈ K) :
    tsupport (Model.fourier (fun x => (∫ t, a t * coordinateWave (u t) x ∂μ) * χ x)) ⊆ K := by
  apply closure_minimal _ hK
  intro ξ hs
  by_contra hn
  apply hs
  rw [fourier_of_spectral_cutoff μ hu ha hia hχ hiχ]
  apply integral_eq_zero_of_ae
  filter_upwards [hfreq] with t ht
  have hm : ξ-u t ∉ tsupport (Model.fourier χ) := fun h =>
    hn (by simpa using ht _ h)
  rw [image_eq_zero_of_notMem_tsupport hm, mul_zero]
  rfl

#print axioms Work2.norm_coordinateWave
#print axioms Work2.continuous_coordinateWave
#print axioms Work2.fourier_of_spectral_cutoff
#print axioms Work2.tsupport_spectral_cutoff_subset

end Work2
