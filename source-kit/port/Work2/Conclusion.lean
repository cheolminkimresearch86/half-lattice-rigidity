module

public import Work2.RealErgodic
public import Work2.Spectrum
public import Work2.ReducedPairs

@[expose] public section

/-! Terminal assembly of both conclusions. The two analytic inputs are named
in the type: the full pair covariance kernel and the conditional collision
calculation. In particular this file does not assert TheoremOneTarget. -/
noncomputable section
open MeasureTheory Set
open Work2.Windows
namespace Work2.Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

def collision (Q : Measure (ℤ → ℕ)) : ℝ := 2 * ∫ N, (Work2.falling2 (N 0) : ℝ) ∂Q

theorem occupation_expectation (hX : Measurable X) (hu : UnitIntensity P X)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (j : ℤ) :
    (∫ N : ℤ → ℕ, (N j : ℝ) ∂occupationLaw P X) = 1/2 := by
  have hf : Measurable (fun N : ℤ → ℕ => (N j : ℝ)) :=
    (measurable_of_countable fun n : ℕ => (n:ℝ)).comp (measurable_pi_apply j)
  rw [occupationLaw, integral_map (Config.measurable_occupation.comp hX).aemeasurable hf.aestronglyMeasurable]
  exact occupation_mean hu hl j

theorem simple_of_collision_zero (hX : Measurable X) (hs : Stationary P X)
    [IsProbabilityMeasure P] (hm : LocalMoment P X 3)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (hz : collision (occupationLaw P X) = 0) :
    ∀ᵐ ω ∂P, (X ω).Simple := by
  let Q := occupationLaw P X
  have hi : Integrable (fun N : ℤ → ℕ => (Work2.falling2 (N 0):ℝ)) Q := by
    have h := (occupation_memLp_two hX hm 0).integrable_sq
    have hmeas : Measurable (fun N : ℤ → ℕ => (Work2.falling2 (N 0):ℝ)) :=
      (measurable_of_countable fun n : ℕ => (Work2.falling2 n : ℝ)).comp (measurable_pi_apply 0)
    apply h.mono' hmeas.aestronglyMeasurable
    apply ae_of_all
    intro N
    simp only [Real.norm_natCast]
    exact_mod_cast (show Work2.falling2 (N 0) ≤ (N 0)^2 by
      rw [Work2.falling2, pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have hz' : (∫ N : ℤ → ℕ, (Work2.falling2 (N 0):ℝ) ∂Q) = 0 := by
    change 2 * _ = 0 at hz
    linarith
  have h0 : ∀ᵐ N : ℤ → ℕ ∂Q, N 0 ≤ 1 := by
    have h := (integral_eq_zero_iff_of_nonneg (by intro N; positivity) hi).mp hz'
    filter_upwards [h] with N hn
    by_contra! hbig
    have hp := Work2.falling2_pos_of_ge_two (N 0) (by omega)
    change (Work2.falling2 (N 0) : ℝ) = 0 at hn
    exact (Nat.ne_of_gt hp) (by exact_mod_cast hn)
  have hall : ∀ᵐ N : ℤ → ℕ ∂Q, ∀ j, N j ≤ 1 := by
    apply ae_all_iff.mpr
    intro j
    simpa [siteShift] using (occupationLaw_invariant hX hs j).quasiMeasurePreserving.ae h0
  have h := ae_of_ae_map (Config.measurable_occupation.comp hX).aemeasurable hall
  filter_upwards [hl,h] with ω hω h'
  exact (Config.simple_iff_occupation _ hω).2 h'

theorem uncentered_pair (Q : Measure (ℤ → ℕ)) [IsProbabilityMeasure Q]
    (hL : ∀ j : ℤ, MemLp (fun N : ℤ → ℕ => (N j : ℝ)) 2 Q)
    (hmean : ∀ j : ℤ, (∫ N : ℤ → ℕ, (N j : ℝ) ∂Q) = 1/2) (j : ℤ) :
    (∫ N : ℤ → ℕ, (N 0 : ℝ) * N j ∂Q) - 1/4 = Work2.occupationCov Q j := by
  have hL' (i : ℤ) : MemLp (Work2.siteFluctuation i) 2 Q := (hL i).sub (memLp_const _)
  have hprod : Integrable (fun N => Work2.siteFluctuation 0 N * Work2.siteFluctuation j N) Q := (hL' 0).integrable_mul (hL' j)
  have h₀ := ((hL 0).integrable one_le_two).div_const 2
  have hj := ((hL j).integrable one_le_two).div_const 2
  have eq (N : ℤ → ℕ) : (N 0:ℝ)*N j = Work2.siteFluctuation 0 N * Work2.siteFluctuation j N
      + (N 0:ℝ)/2 + (N j:ℝ)/2 - 1/4 := by dsimp [Work2.siteFluctuation]; ring
  simp_rw [eq]
  have hp₀ : Integrable (fun N => Work2.siteFluctuation 0 N * Work2.siteFluctuation j N + (N 0:ℝ)/2) Q := hprod.add h₀
  have hpsum : Integrable (fun N => Work2.siteFluctuation 0 N * Work2.siteFluctuation j N + (N 0:ℝ)/2 + (N j:ℝ)/2) Q := hp₀.add hj
  rw [integral_sub hpsum (integrable_const (1/4:ℝ)), integral_add hp₀ hj,
    integral_add hprod h₀, integral_div, integral_div, hmean 0, hmean j]
  simp only [Work2.occupationCov, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  ring

theorem pair_and_simplicity_of_collision_value [IsProbabilityMeasure P]
    (hX : Measurable X) (hs : Stationary P X) (hu : UnitIntensity P X)
    (hm : LocalMoment P X 3) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported)
    (hcov : PairCovarianceFormula (occupationLaw P X) (collision (occupationLaw P X)))
    (hvalue : collision (occupationLaw P X) = (occupationLaw P X).real (vacant 1 ∪ vacant 0)/4) :
    (∀ᵐ ω ∂P, (X ω).Simple) ∧ PairConclusion P X := by
  let Q := occupationLaw P X
  letI : IsProbabilityMeasure Q := occupationLaw_probability hX
  have h₂ := occupation_memLp_two hX hm
  have hL (i : ℕ) : MemLp (centeredOccupation i) 2 Q := (h₂ (i:ℤ)).sub (memLp_const _)
  have hlo := collision_lower_of_pair Q (collision Q) (fun i j => (hL i).integrable_mul (hL j)) hcov
  have hz := (Work2.spectral_scalar_closure (collision Q) (Q.real (vacant 1 ∪ vacant 0))
    ENNReal.toReal_nonneg hlo hvalue).2
  have hsi := simple_of_collision_zero hX hs hm hl hz
  refine ⟨hsi,pairConclusion_of_reference hX hs hl hsi ?_⟩
  have hcov' : PairCovarianceFormula Q 0 := hz ▸ hcov
  have hnat (n : ℕ) : Work2.occupationCov Q (n:ℤ) = Work2.referenceCov (n:ℤ) := by
    have h := hcov' 0 n
    simpa [Work2.occupationCov, Work2.referenceCov, centeredOccupation,
      Work2.siteFluctuation, eq_comm] using h
  intro j
  have hc : Work2.occupationCov Q j = Work2.referenceCov j := by
    obtain ⟨n, rfl|rfl⟩ := Int.eq_nat_or_neg j
    · exact hnat n
    · rw [Work2.occupationCov_even Q (occupationLaw_invariant hX hs), hnat]
      simp [Work2.referenceCov, Work2.halfSine_neg]
  have hmeas : Measurable (fun N : ℤ → ℕ => (N 0:ℝ) * N j) := by fun_prop
  have he := uncentered_pair Q h₂ (occupation_expectation hX hu hl) j
  change (∫ N : ℤ → ℕ, (N 0:ℝ)*N j ∂P.map (Config.occupation ∘ X)) - 1/4 = _ at he
  rw [integral_map (Config.measurable_occupation.comp hX).aemeasurable hmeas.aestronglyMeasurable] at he
  exact he.trans hc

end Work2.Model
