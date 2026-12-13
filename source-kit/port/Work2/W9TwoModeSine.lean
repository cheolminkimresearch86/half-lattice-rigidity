module

public import Work2.W9PrimeBalancedPair
public import Work2.SineMixedPair

@[expose] public section

/-! A direct quantitative two-mode prime-to-sine comparison for complex
Schwartz tests. The constants use Fourier Schwartz seminorms of the actual
tests. The smoothed series comparison also keeps the off-diagonal error. -/
noncomputable section
open MeasureTheory Set SchwartzMap
open scoped FourierTransform ContDiff
namespace Work2.Arithmetic

def twoSineCovariance (f g : SchwartzMap ℝ ℂ) : ℂ :=
  (∫ x,f x*g x)-(∫ p : ℝ×ℝ,f p.1*g p.2*(sineKernel (p.2-p.1):ℂ)^2)

def fourierAmplitude (n : ℕ) (f : SchwartzMap ℝ ℂ) : ℝ :=
  SchwartzMap.seminorm ℝ 0 n (fourierTransformCLM ℝ f)

def productSlope (f g : SchwartzMap ℝ ℂ) : ℝ :=
  fourierAmplitude 1 f*fourierAmplitude 0 g + fourierAmplitude 0 f*fourierAmplitude 1 g

private theorem amp_nonneg (n : ℕ) (f : SchwartzMap ℝ ℂ) : 0≤fourierAmplitude n f :=
  apply_nonneg _ _

private theorem amplitude_bound (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    ‖𝓕 (f:ℝ→ℂ) x‖≤fourierAmplitude 0 f := (fourierTransformCLM ℝ f).norm_le_seminorm ℝ x

private theorem slope_bound (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    ‖deriv (𝓕 (f:ℝ→ℂ)) x‖≤fourierAmplitude 1 f := by
  simpa only [pow_zero,one_mul,iteratedDeriv_one] using! (fourierTransformCLM ℝ f).le_seminorm' ℝ 0 1 x

theorem two_mode_sine_diagonal {T : ℝ} (hT : 1<T) (hl : 1≤Real.log T) (b : Fin 2→ℝ)
    (F : Fin 2→SchwartzMap ℝ ℂ) (hb : 0≤b 0) (hab : b 0+b 1<2)
    (hs : ∀ i,tsupport (𝓕 ((F i):ℝ→ℂ)) ⊆ Icc (-b i) (b i)) :
    ‖primeDiagonal T b (fun i => 𝓕 ((F i):ℝ→ℂ)) - twoSineCovariance (F 0) (F 1)‖ ≤
      ((10*(b 0+1)+128)/Real.log T)*(2*productSlope (F 0) (F 1))*(b 0+1) := by
  let G (i : Fin 2) := fourierTransformCLM ℝ (F i)
  let H' (u : ℝ) := deriv (G 0) u*G 1 (-u) + G 0 u*(-deriv (G 1) (-u))
  have dh (u : ℝ) : HasDerivAt (fun u => G 0 u*G 1 (-u)) (H' u) u := by
    have h := (G 1).differentiableAt.hasDerivAt.scomp u (hasDerivAt_neg' (x:=u))
    simpa [H',Function.comp_def] using! (G 0).differentiableAt.hasDerivAt.mul h
  have dc (i : Fin 2) : Continuous (deriv (G i)) := (derivCLM ℝ ℂ (G i)).continuous
  have hc : Continuous H' := ((dc 0).mul ((G 1).continuous.comp continuous_neg)).add
    ((G 0).continuous.mul ((dc 1).comp continuous_neg).neg)
  have hD : 0≤productSlope (F 0) (F 1) := add_nonneg
    (mul_nonneg (amp_nonneg ..) (amp_nonneg ..)) (mul_nonneg (amp_nonneg ..) (amp_nonneg ..))
  have bound (x : ℝ) : ‖H' x‖≤productSlope (F 0) (F 1) := by
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,norm_neg]
    exact add_le_add
      (mul_le_mul (slope_bound (F 0) x) (amplitude_bound (F 1) (-x)) (norm_nonneg _) (amp_nonneg ..))
      (mul_le_mul (amplitude_bound (F 0) x) (slope_bound (F 1) (-x)) (norm_nonneg _) (amp_nonneg ..))
  have hd := primeDiagonal_two_covariance hT hl b (fun i => (G i:ℝ→ℂ))
    (fun i => (subset_tsupport _).trans (hs i)) (by linarith : 0≤b 0+1) (by linarith) hD H' dh hc
    (fun x _ => bound x)
  rw [twoSineCovariance,sine_mixed_pair hab (F 0) (F 1) (hs 0) (hs 1)]
  simpa only [mul_assoc] using! hd

/-- Full smoothed signed prime series at order two, with its distinct-frequency
and equal-product errors kept separately. All test size constants come from
the supplied Schwartz functions. -/
theorem two_mode_prime_to_sine {T : ℝ} (hT : 1<T) (hl : 1≤Real.log T) (b : Fin 2→ℝ)
    (F : Fin 2→SchwartzMap ℝ ℂ) (hb : ∀ i,0≤b i)
    (hs : ∀ i,tsupport (𝓕 ((F i):ℝ→ℂ)) ⊆ Icc (-b i) (b i))
    {h : ℝ→ℂ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) {D : ℚ}
    (hD : D<2) (hband : (∑ i,b i)≤(D:ℝ)) :
    ‖(T:ℂ)⁻¹*(∫ s : ℝ, h (s/T)*∏ i,primeSeries T (𝓕 ((F i):ℝ→ℂ)) s) -
        twoSineCovariance (F 0) (F 1)*(∫ x : ℝ,h x)‖ ≤
      (2^(integrationDepth D)*(∫ x : ℝ, ‖iteratedDeriv (integrationDepth D) h x‖)*
        (∏ i,4*b i*fourierAmplitude 0 (F i)))/T +
      (((10*(b 0+1)+128)/Real.log T)*(2*productSlope (F 0) (F 1))*(b 0+1))*‖∫ x : ℝ,h x‖ := by
  let E := (T:ℂ)⁻¹*(∫ s : ℝ, h (s/T)*∏ i,primeSeries T (𝓕 ((F i):ℝ→ℂ)) s)
  let Z := ∫ x : ℝ,h x
  let P := primeDiagonal T b (fun i => 𝓕 ((F i):ℝ→ℂ))
  let C := twoSineCovariance (F 0) (F 1)
  have h₁ := prime_off_diagonal_rational hT b (fun i => fourierAmplitude 0 (F i)) hb
    (fun i => amp_nonneg ..) (fun i => 𝓕 ((F i):ℝ→ℂ)) (fun i x => amplitude_bound (F i) x)
    (fun i => (subset_tsupport _).trans (hs i)) hh hc hD hband
  have hsum : b 0+b 1<2 := by
    rw [Fin.sum_univ_two] at hband
    exact lt_of_le_of_lt hband (by exact_mod_cast hD)
  have h₂ := two_mode_sine_diagonal hT hl b F (hb 0) hsum hs
  calc
    ‖E-C*Z‖ = ‖(E-P*Z)+(P-C)*Z‖ := by congr 1;ring
    _ ≤ ‖E-P*Z‖+‖(P-C)*Z‖ := norm_add_le .. 
    _ ≤ _ := by rw [norm_mul];exact add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ (norm_nonneg Z))

#print axioms two_mode_prime_to_sine
#print axioms two_mode_sine_diagonal
end Work2.Arithmetic
