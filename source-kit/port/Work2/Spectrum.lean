module

public import Work2.Core
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Dirac
public import Mathlib.Tactic.Ring

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Covariance of the stationary occupation law in Section 2. The positive
Toeplitz form is derived directly from a square, before any spectral theorem.
The last lemma isolates the missing point of the frequency circle. -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Work2

noncomputable def siteFluctuation (j : ℤ) (N : ℤ → ℕ) : ℝ := (N j : ℝ) - 1/2

noncomputable def occupationCov (Q : Measure (ℤ → ℕ)) (j : ℤ) : ℝ :=
  ∫ N, siteFluctuation 0 N * siteFluctuation j N ∂Q

theorem measurable_siteFluctuation (j : ℤ) : Measurable (siteFluctuation j) :=
  ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (measurable_pi_apply j)).sub_const _

/-- For a half-intensity occupation the excess variance is its ordered
same-site distinct-label moment. Multiplicities are unrestricted. -/
theorem occupationCov_zero (Q : Measure (ℤ → ℕ)) [IsProbabilityMeasure Q]
    (h₂ : MemLp (fun N : ℤ → ℕ => (N 0 : ℝ)) 2 Q) :
    occupationCov Q 0 = 1/4 + ∫ N, (falling2 (N 0) : ℝ) ∂Q := by
  have ha (n : ℕ) : (falling2 n : ℝ) = (n : ℝ)^2 - n := by
    cases n <;> simp [falling2] <;> ring
  have hpoint (N : ℤ → ℕ) : siteFluctuation 0 N * siteFluctuation 0 N =
      ((N 0 : ℝ)^2 - (N 0 : ℝ)) + 1/4 := by dsimp [siteFluctuation]; ring
  simp_rw [occupationCov, hpoint, ha]
  have hint : Integrable (fun N : ℤ → ℕ => (N 0 : ℝ)^2 - (N 0 : ℝ)) Q :=
    h₂.integrable_sq.sub (h₂.integrable one_le_two)
  rw [integral_add hint (integrable_const (1/4 : ℝ))]
  simp [add_comm]

/-- A single shift reduces both indices to the anchored lag. -/
theorem occupationCov_lag (Q : Measure (ℤ → ℕ))
    (hs : ∀ i : ℤ, MeasurePreserving (fun (N : ℤ → ℕ) j => N (i+j)) Q Q) (i j : ℤ) :
    occupationCov Q (j-i) = ∫ N, siteFluctuation i N * siteFluctuation j N ∂Q := by
  let g : (ℤ → ℕ) → ℝ := fun N => siteFluctuation 0 N * siteFluctuation (j-i) N
  have hm : Measurable g := (measurable_siteFluctuation _).mul (measurable_siteFluctuation _)
  have h := integral_map (μ := Q) (hs i).measurable.aemeasurable (f := g) hm.aestronglyMeasurable
  rw [(hs i).map_eq] at h
  simpa [g, siteFluctuation, occupationCov, show i + (j - i) = j by omega] using h

theorem occupationCov_even (Q : Measure (ℤ → ℕ))
    (hs : ∀ i : ℤ, MeasurePreserving (fun (N : ℤ → ℕ) j => N (i+j)) Q Q) (j : ℤ) :
    occupationCov Q (-j) = occupationCov Q j := by
  simpa [occupationCov, mul_comm] using occupationCov_lag Q hs j 0

/-- A positive real Toeplitz form, computed as the variance integral of a finite
centered linear combination. Only second moments are needed. -/
theorem occupationCov_pos (Q : Measure (ℤ → ℕ))
    (hs : ∀ i : ℤ, MeasurePreserving (fun (N : ℤ → ℕ) j => N (i+j)) Q Q)
    (h₂ : ∀ i, MemLp (siteFluctuation i) 2 Q) (s : Finset ℤ) (a : ℤ → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * occupationCov Q (j-i) := by
  let term : ℤ → ℤ → (ℤ → ℕ) → ℝ := fun i j N =>
    (a i * siteFluctuation i N) * (a j * siteFluctuation j N)
  have ht (i j : ℤ) : Integrable (term i j) Q :=
    ((h₂ i).const_mul (a i)).integrable_mul ((h₂ j).const_mul (a j))
  have hrep (i j : ℤ) : a i * a j * occupationCov Q (j-i) = ∫ N, term i j N ∂Q := by
    rw [occupationCov_lag Q hs, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun N => by dsimp [term]; ring)
  simp_rw [hrep]
  conv in (∑ i ∈ s, _) =>
    enter [2, i]
    rw [← integral_finsetSum s (fun j _ => ht i j)]
  rw [← integral_finsetSum s (fun i _ => integrable_finsetSum s (fun j _ => ht i j))]
  apply integral_nonneg
  intro N
  have h := sq_nonneg (∑ i ∈ s, a i * siteFluctuation i N)
  rw [sq, Finset.sum_mul] at h
  simpa only [Pi.zero_apply, Finset.sum_apply, Finset.mul_sum, term] using h

/-- Positivity for arbitrary complex coefficients: the real part splits into
the quadratic forms of their real and imaginary parts. -/
theorem occupationCov_complex_pos (Q : Measure (ℤ → ℕ))
    (hs : ∀ i : ℤ, MeasurePreserving (fun (N : ℤ → ℕ) j => N (i+j)) Q Q)
    (h₂ : ∀ i, MemLp (siteFluctuation i) 2 Q) (s : Finset ℤ) (a : ℤ → ℂ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, (star (a i) * a j).re * occupationCov Q (j-i) := by
  have h := add_nonneg (occupationCov_pos Q hs h₂ s (fun i => (a i).re))
    (occupationCov_pos Q hs h₂ s (fun i => (a i).im))
  simpa [Complex.mul_re, add_mul, Finset.sum_add_distrib] using h

/-- When two circle measures agree on the open fundamental interval, the only
unresolved part is a Dirac mass at its missing class. -/
theorem measure_eq_diffuse_add_boundary {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (σ D : Measure α) (b : α)
    (hlocal : σ.restrict ({b}ᶜ) = D.restrict ({b}ᶜ)) (hD : D {b} = 0) :
    σ = D + σ {b} • Measure.dirac b := by
  have h₁ := Measure.restrict_add_restrict_compl (μ := σ) (measurableSet_singleton b)
  have h₂ := Measure.restrict_add_restrict_compl (μ := D) (measurableSet_singleton b)
  rw [Measure.restrict_singleton, hD, zero_smul, zero_add] at h₂
  rw [Measure.restrict_singleton, hlocal, h₂, add_comm] at h₁
  exact h₁.symm

#print axioms measurable_siteFluctuation
#print axioms occupationCov_zero
#print axioms occupationCov_lag
#print axioms occupationCov_even
#print axioms occupationCov_pos
#print axioms occupationCov_complex_pos
#print axioms measure_eq_diffuse_add_boundary

end Work2
