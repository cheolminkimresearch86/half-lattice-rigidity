module

public import Work2.TripleBand
public import Work2.Model
public import Work2.Poisson
public import Work2.Averages

@[expose] public section

/-! A sampling route to the reference null integral. The unsmoothed product
vanishes at every point of the half-lattice square. The last theorem isolates
the quadrature equality for the smoothed product. -/

open MeasureTheory Filter
open scoped Topology

namespace Work2

noncomputable def referenceThree (z : ℝ × ℝ) : ℝ :=
  Model.sineDensity ![0, z.1, z.2]

theorem referenceThree_eq (x y : ℝ) :
    referenceThree (x,y) = 1 - sineKernel x ^ 2 - sineKernel y ^ 2 -
      sineKernel (x-y)^2 + 2 * realTriple 1 (x,y) := by
  unfold referenceThree Model.sineDensity realTriple
  refine (Matrix.det_fin_three (sineGram ![0,x,y])).trans ?_
  unfold sineGram
  have hxy : sineKernel (y-x) = sineKernel (x-y) := by rw [← sineKernel_neg (x-y)]; congr 1; ring
  simp [hxy]
  ring

theorem referenceThree_measurable : Measurable referenceThree := by
  have h : referenceThree = fun z : ℝ × ℝ => 1 - sineKernel z.1 ^ 2 - sineKernel z.2 ^ 2 -
      sineKernel (z.1-z.2)^2 + 2 * realTriple 1 z := funext fun z => referenceThree_eq _ _
  rw [h]
  unfold realTriple
  fun_prop

theorem abs_referenceThree_le (z : ℝ × ℝ) : |referenceThree z| ≤ 6 := by
  exact (abs_sineGram_det_le (![0,z.1,z.2] : Fin 3 → ℝ)).trans (by norm_num [Nat.factorial])

theorem referenceThree_times_triangle_grid_zero (i j : ℤ) :
    realTriple 1 (((i:ℝ)/2),((j:ℝ)/2)) * referenceThree (((i:ℝ)/2),((j:ℝ)/2)) = 0 := by
  by_cases hi : i = 0
  · subst i
    apply mul_eq_zero_of_right
    apply Matrix.det_zero_of_row_eq (i := (0:Fin 3)) (j := 1) (by decide)
    funext k
    simp
  by_cases hj : j = 0
  · subst j
    apply mul_eq_zero_of_right
    apply Matrix.det_zero_of_row_eq (i := (0:Fin 3)) (j := 2) (by decide)
    funext k
    simp
  by_cases he : i = j
  · subst j
    apply mul_eq_zero_of_right
    apply Matrix.det_zero_of_row_eq (i := (1:Fin 3)) (j := 2) (by decide)
    rfl
  apply mul_eq_zero_of_left
  have hz := halfSine_triangle_distinct_zero 0 i j (Ne.symm hi) (Ne.symm hj) he
  have hxy : sineKernel ((j:ℝ)/2 - (i:ℝ)/2) = sineKernel ((i:ℝ)/2 - (j:ℝ)/2) := by
    rw [← sineKernel_neg ((i:ℝ)/2 - (j:ℝ)/2)]; congr 1; ring
  simp [triangleKernel, halfSine, realTriple, sub_div, hxy] at hz ⊢
  exact hz

/-- Tensorization of the half-grid quadrature in the two physical coordinates.
The mixed integrability hypotheses are exactly the conditions for Tonelli/Fubini. -/
theorem half_grid_quadrature_of_slices (F : ℝ × ℝ → ℝ) (hf : Integrable F)
    (hm : ∀ j : ℤ, Integrable fun y : ℝ => F ((j:ℝ)/2,y))
    (hms : Summable fun j : ℤ => ∫ y : ℝ, ‖F ((j:ℝ)/2,y)‖)
    (hs : Summable fun z : ℤ × ℤ => F (((z.1:ℝ)/2),((z.2:ℝ)/2)))
    (hx : ∀ y, (∫ x : ℝ, F (x,y)) = (1/2) * ∑' i : ℤ, F ((i:ℝ)/2,y))
    (hy : ∀ i : ℤ, (∫ y : ℝ, F ((i:ℝ)/2,y)) = (1/2) * ∑' j : ℤ, F ((i:ℝ)/2,(j:ℝ)/2)) :
    (∫ z : ℝ × ℝ, F z) = (1/4) * ∑' z : ℤ × ℤ, F (((z.1:ℝ)/2),((z.2:ℝ)/2)) := by
  change (∫ z : ℝ × ℝ, F z ∂volume.prod volume) = _
  rw [integral_prod_symm F hf, hs.tsum_prod]
  simp_rw [hx]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hm hms]
  simp_rw [hy, tsum_mul_left]
  ring

/-- A real physical slice can be tested using the complex Schwartz Fourier API. -/
theorem half_grid_real_slice (f : ℝ → ℝ) (g : SchwartzMap ℝ ℂ)
    (hg : ∀ x, g x = (f x : ℂ))
    (hs : tsupport (SchwartzMap.fourierTransformCLM ℝ g) ⊆ Set.Ioo (-2) 2) :
    (∫ t, f t) = (1/2) * ∑' j : ℤ, f ((j:ℝ)/2) := by
  have h := poisson_half_strict g hs 0
  simp_rw [zero_add, hg] at h
  rw [← Complex.ofReal_tsum, integral_complex_ofReal] at h
  have hh : (∑' j : ℤ, f ((j:ℝ)/2)) = 2 * ∫ x, f x := by exact_mod_cast h
  linarith

/-- Two-dimensional Poisson sampling for an integrable real function with
narrow-band Schwartz coordinate slices. The one-dimensional Nyquist formula
is proved by Poisson summation; both changes of order are covered above. -/
theorem half_grid_poisson_two (F : ℝ × ℝ → ℝ) (hf : Integrable F)
    (hm : ∀ j : ℤ, Integrable fun y : ℝ => F ((j:ℝ)/2,y))
    (hms : Summable fun j : ℤ => ∫ y : ℝ, ‖F ((j:ℝ)/2,y)‖)
    (hs : Summable fun z : ℤ × ℤ => F (((z.1:ℝ)/2),((z.2:ℝ)/2)))
    (hx : ∀ y : ℝ, ∃ g : SchwartzMap ℝ ℂ, (∀ x, g x = (F (x,y) : ℂ)) ∧
      tsupport (SchwartzMap.fourierTransformCLM ℝ g) ⊆ Set.Ioo (-2) 2)
    (hy : ∀ j : ℤ, ∃ g : SchwartzMap ℝ ℂ, (∀ y, g y = (F ((j:ℝ)/2,y) : ℂ)) ∧
      tsupport (SchwartzMap.fourierTransformCLM ℝ g) ⊆ Set.Ioo (-2) 2) :
    (∫ z : ℝ × ℝ, F z) = (1/4) * ∑' z : ℤ × ℤ, F (((z.1:ℝ)/2),((z.2:ℝ)/2)) := by
  apply half_grid_quadrature_of_slices F hf hm hms hs
  · intro y
    obtain ⟨g, hg, hsup⟩ := hx y
    exact half_grid_real_slice _ g hg hsup
  · intro j
    obtain ⟨g, hg, hsup⟩ := hy j
    exact half_grid_real_slice _ g hg hsup

theorem reference_integral_zero_of_cutoff_quadrature
    {r ε : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1)) (hr' : ∀ n, 1/2 ≤ r n)
    (he : Tendsto ε atTop (𝓝 0)) {χ : ℝ × ℝ → ℝ} (hc : Continuous χ) (hχ : χ 0 = 1)
    {B : ℝ} (hB : ∀ z, |χ z| ≤ B)
    (hq : ∀ n, (∑' j : ℤ × ℤ, cutoffTriple (r n) (ε n) χ (((j.1:ℝ)/2),((j.2:ℝ)/2)) *
        ((1/4)*referenceThree (((j.1:ℝ)/2),((j.2:ℝ)/2)))) =
      ∫ z : ℝ × ℝ, cutoffTriple (r n) (ε n) χ z * referenceThree z) :
    (∫ z : ℝ × ℝ, realTriple 1 z * referenceThree z) = 0 := by
  have hD (j : ℤ × ℤ) : |(1/4)*referenceThree (((j.1:ℝ)/2),((j.2:ℝ)/2))| ≤ 6/4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    linarith [abs_referenceThree_le (((j.1:ℝ)/2),((j.2:ℝ)/2))]
  rw [← transfer_triple_cutoff hr hr' he hc hχ hB referenceThree_measurable abs_referenceThree_le hD hq]
  calc
    _ = ∑' _ : ℤ × ℤ, (0:ℝ) := tsum_congr fun j => by
      rw [mul_left_comm, referenceThree_times_triangle_grid_zero, mul_zero]
    _ = 0 := tsum_zero

#print axioms Work2.half_grid_real_slice
#print axioms Work2.half_grid_poisson_two
#print axioms Work2.referenceThree_eq
#print axioms Work2.referenceThree_measurable
#print axioms Work2.abs_referenceThree_le
#print axioms Work2.referenceThree_times_triangle_grid_zero
#print axioms Work2.half_grid_quadrature_of_slices
#print axioms Work2.reference_integral_zero_of_cutoff_quadrature

end Work2
