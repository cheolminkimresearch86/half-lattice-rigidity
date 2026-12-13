module

public import Work2.OrderTwo
public import Work2.CircleUniqueness
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! The unique period-two Herglotz measure for the recovered covariance,
constructed directly without appealing to a general representation theorem. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Work2

local instance : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩

abbrev freqInterval : Measure ℝ := volume.restrict (Ioc (-1:ℝ) 1)

/-- Pushforward of |x| dx / 4 on one period. -/
def diffuseSpectrum : Measure (AddCircle (2:ℝ)) :=
  Measure.map (fun x : ℝ => (x : AddCircle (2:ℝ)))
    (freqInterval.withDensity (fun x => ENNReal.ofReal (|x|/4)))

private lemma freq_integrable (g : ℝ → ℂ) (h : Continuous g) : Integrable g freqInterval :=
  (h.integrableOn_Icc).mono_set Ioc_subset_Icc_self

instance : IsFiniteMeasure diffuseSpectrum := by
  have h : Integrable (fun x : ℝ => |x|/4) freqInterval :=
    ((show Continuous (fun x : ℝ => |x|/4) by fun_prop).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  haveI := isFiniteMeasure_withDensity_ofReal h.hasFiniteIntegral
  unfold diffuseSpectrum
  infer_instance

instance : NullSingletonClass diffuseSpectrum := by
  constructor
  intro ξ
  let π := fun x : ℝ => (x : AddCircle (2:ℝ))
  change Measure.map π _ {ξ} = 0
  rw [Measure.map_apply (show Measurable π from (AddCircle.continuous_mk' 2).measurable)
    (measurableSet_singleton ξ)]
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply ((measurableSet_singleton ξ).preimage
    (show Measurable π from (AddCircle.continuous_mk' 2).measurable))]
  let e := AddCircle.equivIoc (2:ℝ) (-1)
  apply measure_mono_null (t := {(e ξ).val}) _ (measure_singleton _)
  rintro x ⟨hx,hI⟩
  have hI' : x ∈ Ioc (-1:ℝ) (-1+2) := by norm_num at *; exact hI
  have he : e (π x) = ⟨x,hI'⟩ := by rw [Equiv.apply_eq_iff_eq_symm_apply]; rfl
  change π x = ξ at hx
  change x = (e ξ).val
  rw [← hx, he]

private lemma phase_at (j : ℤ) (x : ℝ) :
    fourier j (x : AddCircle (2:ℝ)) =
      (Real.cos ((j:ℝ)*Real.pi*x):ℂ) + (Real.sin ((j:ℝ)*Real.pi*x):ℂ)*Complex.I := by
  rw [fourier_coe_apply, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
  congr 1; push_cast; ring

private theorem weighted_odd_sine (j : ℤ) :
    (∫ x, |x| * Real.sin ((j:ℝ)*Real.pi*x) ∂freqInterval) = 0 := by
  let g := fun x : ℝ => |x| * Real.sin ((j:ℝ)*Real.pi*x)
  have hn (x : ℝ) : g (-x) = -g x := by simp [g,mul_neg]
  have h := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := 1) g
  simp only [hn, intervalIntegral.integral_neg, neg_neg] at h
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)] at h
  change (∫ x, g x ∂freqInterval) = 0
  linarith

theorem diffuseSpectrum_fourier (j : ℤ) :
    (∫ x, fourier j x ∂diffuseSpectrum) = (referenceCov j : ℂ) := by
  rw [diffuseSpectrum, integral_map (φ := fun x : ℝ => (x : AddCircle (2:ℝ))) (AddCircle.continuous_mk' (2:ℝ)).measurable.aemeasurable
    (fourier j).continuous.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  let A := fun x : ℝ => ((|x| * Real.cos ((j:ℝ)*Real.pi*x):ℝ):ℂ)
  let B := fun x : ℝ => ((|x| * Real.sin ((j:ℝ)*Real.pi*x):ℝ):ℂ)
  have h (x : ℝ) : (ENNReal.ofReal (|x|/4)).toReal • fourier j (x : AddCircle (2:ℝ)) =
      (1/4:ℂ)*(A x+B x*Complex.I) := by
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, phase_at]
    dsimp [A,B]; push_cast; ring
  simp_rw [h]
  have hA := freq_integrable A (by dsimp [A]; fun_prop)
  have hB := freq_integrable B (by dsimp [B]; fun_prop)
  rw [integral_const_mul, integral_add hA (hB.mul_const _), integral_mul_const]
  dsimp [A,B]
  rw [integral_complex_ofReal, integral_complex_ofReal, weighted_odd_sine, Complex.ofReal_zero, zero_mul, add_zero]
  have hcoef := diffuse_coefficient j
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)] at hcoef
  have he := congrArg Complex.ofReal hcoef
  push_cast at he
  exact he

/-- The nonnegative Nyquist atom has mass c/2. -/
def pairSpectrum (c : ℝ) : Measure (AddCircle (2:ℝ)) :=
  diffuseSpectrum + ENNReal.ofReal (c/2) • Measure.dirac ((1:ℝ) : AddCircle (2:ℝ))

private instance atomFinite (c : ℝ) : IsFiniteMeasure (ENNReal.ofReal (c/2) • Measure.dirac ((1:ℝ) : AddCircle (2:ℝ))) :=
  Measure.smul_finite _ ENNReal.ofReal_ne_top

instance (c : ℝ) : IsFiniteMeasure (pairSpectrum c) := by unfold pairSpectrum; infer_instance

theorem pairSpectrum_boundary (c : ℝ) :
    pairSpectrum c {((1:ℝ) : AddCircle (2:ℝ))} = ENNReal.ofReal (c/2) := by
  simp [pairSpectrum,Measure.add_apply,Measure.smul_apply]

theorem pairSpectrum_fourier (c : ℝ) (hc : 0≤c) (j : ℤ) :
    (∫ x, fourier j x ∂pairSpectrum c) = ((referenceCov j + (c/2)*(-1:ℝ)^j : ℝ):ℂ) := by
  have hi (μ : Measure (AddCircle (2:ℝ))) [IsFiniteMeasure μ] : Integrable (fourier j) μ :=
    BoundedContinuousFunction.integrable μ (BoundedContinuousFunction.mkOfCompact (fourier j))
  rw [pairSpectrum, integral_add_measure (hi _) (hi _), diffuseSpectrum_fourier, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal (by positivity), Complex.real_smul, phase_at]
  have hcos := Real.cos_add_int_mul_pi 0 j
  simp only [zero_add, Real.cos_zero, mul_one] at hcos
  simp [Real.sin_int_mul_pi, hcos]

theorem occupationCov_of_formula (Q : Measure (ℤ → ℕ))
    (hs : ∀ i : ℤ, MeasurePreserving (fun (N : ℤ → ℕ) j => N (i+j)) Q Q)
    (c : ℝ) (hcov : Windows.PairCovarianceFormula Q c) (j : ℤ) :
    occupationCov Q j = referenceCov j + (c/2)*(-1:ℝ)^j := by
  have hnat (i : ℕ) : occupationCov Q i = referenceCov i + (c/2)*(-1:ℝ)^i := by
    simpa [occupationCov, referenceCov, Windows.centeredOccupation, siteFluctuation, eq_comm] using hcov 0 i
  obtain ⟨i,rfl|rfl⟩ := Int.eq_nat_or_neg j
  · simpa using hnat i
  · rw [occupationCov_even Q hs, hnat]
    simp [referenceCov, halfSine_neg, zpow_neg, ← inv_pow]

/-- Existence and uniqueness of a finite positive representing measure follow
from the explicit coefficient formula and Fourier separation on the circle. -/
theorem pairSpectrum_represents (Q : Measure (ℤ → ℕ))
    (hs : ∀ i : ℤ, MeasurePreserving (fun (N : ℤ → ℕ) j => N (i+j)) Q Q)
    (c : ℝ) (hc : 0≤c) (hcov : Windows.PairCovarianceFormula Q c) :
    (∀ j : ℤ, (∫ x, fourier j x ∂pairSpectrum c) = (occupationCov Q j : ℂ)) ∧
    ∀ (σ : Measure (AddCircle (2:ℝ))) [IsFiniteMeasure σ],
      (∀ j : ℤ, (∫ x, fourier j x ∂σ) = (occupationCov Q j : ℂ)) → σ = pairSpectrum c := by
  have h (j : ℤ) := (pairSpectrum_fourier c hc j).trans
    (congrArg Complex.ofReal (occupationCov_of_formula Q hs c hcov j)).symm
  exact ⟨h,fun σ _ hσ => circle_measure_ext_fourier σ _ (fun j => (hσ j).trans (h j).symm)⟩

/-- The manuscript's explicit spectrum follows from the physical second-order
assumptions alone. The Fourier integrals use the positive sign in its Herglotz
representation. -/
theorem Model.matched_pair_spectrum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Model.Config} (hX : Measurable X)
    (hs : Model.Stationary P X) (hu : Model.UnitIntensity P X) (h₂ : Model.LocalMoment P X 2)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (hm : Model.Matches P X 2) :
    let Q := Model.occupationLaw P X
    let c := Model.collision Q
    (∀ j : ℤ, (∫ x, _root_.fourier j x ∂pairSpectrum c) = (occupationCov Q j : ℂ)) ∧
      ∀ (σ : Measure (AddCircle (2:ℝ))) [IsFiniteMeasure σ],
      (∀ j : ℤ, (∫ x, _root_.fourier j x ∂σ) = (occupationCov Q j : ℂ)) → σ = pairSpectrum c := by
  apply pairSpectrum_represents _ (Model.occupationLaw_invariant hX hs)
  · unfold Model.collision; positivity
  · exact Model.pair_covariance_from_matches hX hs hu h₂ hl hm

#print axioms Model.matched_pair_spectrum
#print axioms pairSpectrum_boundary
#print axioms diffuseSpectrum_fourier
#print axioms pairSpectrum_fourier
#print axioms occupationCov_of_formula
#print axioms pairSpectrum_represents
end Work2
