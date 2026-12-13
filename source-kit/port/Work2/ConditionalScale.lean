module

public import Work2.ConditionalPair
public import Work2.SquareTransfer
public import Work2.ConditionalQuarter
public import Work2.OrderTwo

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Conditional means of dilated anchored pair statistics. The normalization
agrees with spatial averaging on the real line. The probability and the
conditional active-site mean are derived from the unconditional pair law. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory SchwartzMap
open scoped ENNReal FourierTransform Topology
namespace Work2.Model
open Work2.Windows
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Config}

def parityPreimage (X : Ω → Config) := {ω | (X ω).occupation ∈ singleParityEvent}

theorem measurableSet_parityPreimage (hX : Measurable X) : MeasurableSet (parityPreimage X) :=
  measurable_singleParityEvent.preimage (Config.measurable_occupation.comp hX)

theorem parityPreimage_mass (hX : Measurable X) (hs : Stationary P X)
    (hm : LocalMoment P X 3) (c : ℝ) (hcov : PairCovarianceFormula (occupationLaw P X) c) :
    P.real (parityPreimage X) = 2 * (occupationLaw P X).real (vacant 1) := by
  let Q := occupationLaw P X
  letI : IsProbabilityMeasure Q := occupationLaw_probability hX
  have h₂ (i : ℕ) : MemLp (centeredOccupation i) 2 Q :=
    (occupation_memLp_two hX hm (i:ℤ)).sub (memLp_const _)
  have h0 := empty_null_of_pair_kernel Q (fun i j : ℕ => halfSine ((j:ℤ)-(i:ℤ)))
    (c/2) (fun i j => (h₂ i).integrable_mul (h₂ j)) hcov
  have half := (parity_conditioning Q (occupationLaw_invariant hX hs) h0).1.1
  have hmap : Q singleParityEvent = P (parityPreimage X) :=
    Measure.map_apply (Config.measurable_occupation.comp hX) measurable_singleParityEvent
  change P.real (parityPreimage X) = 2 * Q.real (vacant 1)
  rw [measureReal_def, ← hmap]
  change Q.real (vacant 1 ∪ vacant 0) = _
  linarith

/-- At every scale L ≥ 1, the unnormalized set integral is the probability
of the parity event times the same conditional occupation pairing. -/
theorem spatial_pair_setIntegral (hX : Measurable X) (hs : Stationary P X)
    (hu : UnitIntensity P X) (hm : LocalMoment P X 3)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (hmatch : Matches P X 2)
    (hp : occupationLaw P X (vacant 1) ≠ 0)
    (w f : SchwartzMap ℝ ℂ) (hw : tsupport (𝓕 (w : ℝ → ℂ)) ⊆ Icc (-1) 1)
    (hw₀ : ∫ t, w t = 1) (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) :
    (∫ ω in parityPreimage X, (X ω).factorialSum (pairTestAt w f L hL) / (L:ℂ) ∂P) =
      (P.real (parityPreimage X) : ℂ) * ∑' k : ℤ, f (k:ℝ) *
        (↑((∫ N : ℤ → ℕ, (N 0:ℝ)*N (2*k) ∂cond (occupationLaw P X) (vacant 1)) - delta k) : ℂ) := by
  let Q := occupationLaw P X
  letI : IsProbabilityMeasure Q := occupationLaw_probability hX
  have h₂ := hm.lower hX (show 2 ≤ 3 by decide)
  have hc := pair_covariance_from_matches hX hs hu h₂ hl hmatch
  have hw' := dilateSchwartz_support w L⁻¹ (inv_pos.mpr hL) hw
  let A : SchwartzMap ℝ ℂ := (L⁻¹ : ℝ) • dilateSchwartz w L⁻¹ (inv_pos.mpr hL)
  let F : SchwartzMap (Coordinates 2) ℂ := (L⁻¹ : ℝ) • pairTestAt w f L hL
  have hA (x : ℝ) : A x = (L : ℂ)⁻¹ * w (x/L) := by
    simp [A, div_eq_inv_mul, Complex.real_smul]
  have hA₀ : ∫ t, A t = 1 := by
    simp_rw [hA]
    rw [integral_const_mul,Measure.integral_comp_div,abs_of_pos hL,hw₀,Complex.real_smul]
    simp [show (L:ℂ) ≠ 0 by exact_mod_cast hL.ne']
  have hA₁ : tsupport (𝓕 (A : ℝ → ℂ)) ⊆ Ioo (-2) 2 := by
    change tsupport (fourierTransformCLM ℝ ((L⁻¹:ℝ) • _)) ⊆ _
    rw [map_smul]
    refine (tsupport_smul_subset_right (fun _ : ℝ => L⁻¹) _).trans (hw'.trans ?_)
    intro x hx
    have hInv : L⁻¹ ≤ 1 := (inv_le_one₀ hL).mpr hL₁
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hF (x : Coordinates 2) : F x = A (x 0) * f (x 1 - x 0) := by
    simp [F,hA,Complex.real_smul,mul_assoc]
  have ha := active_parity_mean Q (collision Q) (occupationLaw_invariant hX hs)
    (fun i => occupation_memLp_two hX hm (i:ℤ)) hc hp
  have res := anchored_pair_conditional hX hu hs hl h₂ A f F hF hA₁ hA₀ hp ha
  have hf (C : Config) : C.factorialSum F = C.factorialSum (pairTestAt w f L hL) / (L:ℂ) := by
    unfold Config.factorialSum
    simp only [F, SchwartzMap.smul_apply, Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul,tsum_mul_left]
  simp_rw [hf] at res
  rw [parityPreimage_mass hX hs hm _ hc, Complex.ofReal_mul]
  exact res

theorem cutoff_pair_conditional_at_scale (hX : Measurable X) (hs : Stationary P X)
    (hu : UnitIntensity P X) (hm : LocalMoment P X 3)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (hmatch : Matches P X 2)
    (hp : occupationLaw P X (vacant 1) ≠ 0)
    (w : SchwartzMap ℝ ℂ) (hw : tsupport (𝓕 (w : ℝ → ℂ)) ⊆ Icc (-1) 1)
    (hw₀ : ∫ t, w t = 1) (n : ℕ) (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) :
    (∫ ω in parityPreimage X, ((X ω).factorialSum (pairTestAt w (cutoffTest n) L hL) / (L:ℂ)).re ∂P) /
      P.real (parityPreimage X) = ∑' k : ℤ, sample n k *
        ((∫ N : ℤ → ℕ, (N 0:ℝ)*N (2*k) ∂cond (occupationLaw P X) (vacant 1)) - delta k) := by
  let Q := occupationLaw P X
  letI : IsProbabilityMeasure Q := occupationLaw_probability hX
  have hm₂ := hm.lower hX (show 2 ≤ 3 by decide)
  have hc := pair_covariance_from_matches hX hs hu hm₂ hl hmatch
  have he : P.real (parityPreimage X) ≠ 0 := by
    rw [parityPreimage_mass hX hs hm _ hc]
    exact mul_ne_zero (by norm_num) (ENNReal.toReal_pos hp (measure_ne_top Q _)).ne'
  have hint := ((integrable_factorial hX hs hu hl (by decide) hm₂ (pairTestAt w (cutoffTest n) L hL)).div_const (L:ℂ)).restrict (s := parityPreimage X)
  let b (k : ℤ) := (∫ N : ℤ → ℕ, (N 0:ℝ)*N (2*k) ∂cond Q (vacant 1)) - delta k
  let z := ∑' k : ℤ, cutoffTest n k * (b k : ℂ)
  have hreal : (∑' k : ℤ, sample n k * b k) = z.re := sample_real_matching n b z rfl
  change _ = ∑' k : ℤ, sample n k * b k
  rw [hreal]
  have h := spatial_pair_setIntegral hX hs hu hm hl hmatch hp w (cutoffTest n) hw hw₀ L hL hL₁
  change _ = (P.real (parityPreimage X) : ℂ) * z at h
  rw [← RCLike.re_eq_complex_re,integral_re hint]
  change ((∫ ω in parityPreimage X, (X ω).factorialSum (pairTestAt w (cutoffTest n) L hL) / (L:ℂ) ∂P)).re / _ = _
  rw [h,Complex.mul_re]
  simp [he, mul_div_cancel_left₀]

#print axioms cutoff_pair_conditional_at_scale

#print axioms parityPreimage_mass
#print axioms spatial_pair_setIntegral
end Work2.Model
