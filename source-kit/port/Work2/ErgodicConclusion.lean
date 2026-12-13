module

public import Work2.Pair
public import Work2.Nyquist

@[expose] public section

/-! Section 5, the discrete part of Corollary 2, with an explicit interface to
the pair calculation, three-point confinement and real-action ergodicity.
Neither fourth moments nor a fourth-order matching hypothesis are used. -/

open MeasureTheory
open scoped BigOperators
namespace Work2.Windows

noncomputable def centeredOccupation (i : ℕ) (N : ℤ → ℕ) : ℝ := N (i:ℤ) - (1/2 : ℝ)

/-- Equation (11) in nonnegative indices; stationarity expresses it using
the lag j-i. The alternating coefficient is exactly c/2. -/
def PairCovarianceFormula (Q : Measure (ℤ → ℕ)) (c : ℝ) : Prop :=
  ∀ i j : ℕ, (∫ N, centeredOccupation i N * centeredOccupation j N ∂Q) =
    (if i=j then (1/2 : ℝ) else 0) - (halfSine ((j:ℤ) - (i:ℤ)))^2/4 +
      (c/2) * (-1)^i * (-1)^j

theorem collision_lower_of_pair (Q : Measure (ℤ → ℕ)) [IsProbabilityMeasure Q]
    (c : ℝ) (hij : ∀ i j, Integrable (fun N => centeredOccupation i N * centeredOccupation j N) Q)
    (hcov : PairCovarianceFormula Q c) : Q.real (vacant 1 ∪ vacant 0)/2 ≤ c := by
  have h := boundary_mass_ge_parity_quarter Q
    (fun i j : ℕ => halfSine ((j:ℤ)-(i:ℤ))) (c/2) hij hcov
  linarith

theorem collision_upper_of_pair (Q : Measure (ℤ → ℕ)) [IsProbabilityMeasure Q]
    (c : ℝ) (hij : Integrable (fun N => centeredOccupation 0 N * centeredOccupation 1 N) Q)
    (h₀ : Integrable (centeredOccupation 0) Q) (h₁ : Integrable (centeredOccupation 1) Q)
    (hm₀ : ∫ N, centeredOccupation 0 N ∂Q = 0) (hm₁ : ∫ N, centeredOccupation 1 N ∂Q = 0)
    (hcov : PairCovarianceFormula Q c) : c ≤ 1/2 - 2/Real.pi^2 := by
  let r := ∫ N, centeredOccupation 0 N * centeredOccupation 1 N ∂Q
  apply collision_upper_of_first_lag c r
  · have h := hcov 0 1
    simpa [r, referenceCov, sub_eq_add_neg, mul_neg_one, add_assoc] using h
  have hsum : Integrable (fun N => centeredOccupation 0 N * centeredOccupation 1 N +
      centeredOccupation 0 N / 2) Q := hij.add (h₀.div_const _)
  have hsum' : Integrable (fun N => centeredOccupation 0 N * centeredOccupation 1 N +
      centeredOccupation 0 N / 2 + centeredOccupation 1 N / 2) Q := hsum.add (h₁.div_const _)
  have hh : 0 ≤ ∫ N, centeredOccupation 0 N * centeredOccupation 1 N +
      centeredOccupation 0 N / 2 + centeredOccupation 1 N / 2 + 1/4 ∂Q := by
    apply integral_nonneg
    intro N
    dsimp [centeredOccupation]
    nlinarith [mul_nonneg (Nat.cast_nonneg (N 0) : 0 ≤ (N 0:ℝ))
        (Nat.cast_nonneg (N 1) : 0 ≤ (N 1:ℝ))]
  rw [integral_add hsum' (integrable_const _), integral_add hsum (h₁.div_const _),
    integral_add hij (h₀.div_const _), integral_div, integral_div, hm₀, hm₁] at hh
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, zero_div, add_zero] at hh
  dsimp [r]
  linarith

/-- The ergodic dichotomy plus pair and triple consequences imply simplicity.
The dichotomy is for the real translation invariant event, not for an
assumed ergodic one-site shift. -/
theorem ergodic_simplicity_of_pair_and_confinement (Q : Measure (ℤ → ℕ)) [IsProbabilityMeasure Q]
    (c : ℝ) (hij : ∀ i j, Integrable (fun N => centeredOccupation i N * centeredOccupation j N) Q)
    (h₀ : Integrable (centeredOccupation 0) Q) (h₁ : Integrable (centeredOccupation 1) Q)
    (hm₀ : ∫ N, centeredOccupation 0 N ∂Q = 0) (hm₁ : ∫ N, centeredOccupation 1 N ∂Q = 0)
    (hcov : PairCovarianceFormula Q c)
    (hconf : ∀ᵐ N ∂Q, ∀ i j : ℤ, 2 ≤ N i → (j-i)%2 = 1 → N j = 0)
    (herg : Q.real (vacant 1 ∪ vacant 0) = 0 ∨ Q.real (vacant 1 ∪ vacant 0) = 1) :
    ∀ᵐ N ∂Q, ∀ j : ℤ, N j ≤ 1 := by
  have hl := collision_lower_of_pair Q c hij hcov
  have hu := collision_upper_of_pair Q c (hij 0 1) h₀ h₁ hm₀ hm₁ hcov
  have hzero := ergodic_scalar_closure c _ herg hl
    (lt_of_le_of_lt hu (sub_lt_self _ (by positivity)))
  have hnull := (measureReal_eq_zero_iff (measure_ne_top Q _)).mp hzero
  have hae : ∀ᵐ N ∂Q, N ∉ (vacant 1 ∪ vacant 0) := by
    simpa only [ae_iff, not_not, Set.setOf_mem_eq] using hnull
  filter_upwards [hconf, hae] with N hN hout
  intro i
  by_contra! hi
  apply hout
  by_cases he : i % 2 = 0
  · left
    intro j hj
    exact hN i j (by omega) (by omega)
  · right
    intro j hj
    exact hN i j (by omega) (by omega)

#print axioms collision_lower_of_pair
#print axioms collision_upper_of_pair
#print axioms ergodic_simplicity_of_pair_and_confinement

end Work2.Windows
