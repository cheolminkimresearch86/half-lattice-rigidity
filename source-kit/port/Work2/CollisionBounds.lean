module

public import Work2.OrderTwo

@[expose] public section

/-! Both scalar bounds on the ordered collision intensity directly from the
physical second-order hypotheses. Vacancy probabilities use the actual
stationary occupation law. -/
open MeasureTheory Set
open Work2.Windows
namespace Work2.Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Config}

theorem collision_bounds_from_pair_matches (hX : Measurable X) (hs : Stationary P X)
    (hu : UnitIntensity P X) (hm : LocalMoment P X 2)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (hmatch : Matches P X 2) :
    (occupationLaw P X).real (vacant 1 ∪ vacant 0)/2 ≤ collision (occupationLaw P X) ∧
      collision (occupationLaw P X) ≤ 1/2 - 2/Real.pi^2 := by
  let Q := occupationLaw P X
  letI : IsProbabilityMeasure Q := occupationLaw_probability hX
  have hu₂ (j : ℤ) : MemLp (fun N : ℤ → ℕ => (N j:ℝ)) 2 Q := by
    have h : Measurable (fun N : ℤ → ℕ => (N j:ℝ)) :=
      (measurable_of_countable fun n : ℕ => (n:ℝ)).comp (measurable_pi_apply j)
    exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).2 (occupationLaw_moment hX hm j)
  have hc₂ (i : ℕ) : MemLp (centeredOccupation i) 2 Q := (hu₂ (i:ℤ)).sub (memLp_const _)
  have hcov := pair_covariance_from_matches hX hs hu hm hl hmatch
  have hmean (i : ℕ) : ∫ N, centeredOccupation i N ∂Q = 0 := by
    unfold centeredOccupation
    rw [integral_sub ((hu₂ (i:ℤ)).integrable one_le_two) (integrable_const _)]
    simp [occupation_expectation hX hu hl,Q]
  exact ⟨collision_lower_of_pair Q _ (fun i j => (hc₂ i).integrable_mul (hc₂ j)) hcov,
    collision_upper_of_pair Q _ ((hc₂ 0).integrable_mul (hc₂ 1)) ((hc₂ 0).integrable one_le_two)
      ((hc₂ 1).integrable one_le_two) (hmean 0) (hmean 1) hcov⟩

/-- The raw reduced zero atom counts identical labels and colliding distinct
labels. Its unit contribution comes from the intensity hypothesis. -/
theorem raw_zero_mass_eq_one_add_collision (hX : Measurable X) (hs : Stationary P X)
    (hu : UnitIntensity P X) (hm : LocalMoment P X 2)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) :
    (∫⁻ ω, (X ω).rawPairs {0} ∂P) = ENNReal.ofReal (1+collision (occupationLaw P X)) := by
  let Q := occupationLaw P X
  letI : IsProbabilityMeasure Q := occupationLaw_probability hX
  have hn (j : ℤ) : Measurable (fun N : ℤ → ℕ => (N j:ℝ)) :=
    (measurable_of_countable fun n : ℕ => (n:ℝ)).comp (measurable_pi_apply j)
  have hL (j : ℤ) : MemLp (fun N : ℤ → ℕ => (N j:ℝ)) 2 Q :=
    (memLp_two_iff_integrable_sq (hn j).aestronglyMeasurable).2 (occupationLaw_moment hX hm j)
  have hlag : Measurable (fun N : ℤ → ℕ => Config.lagCount N 0 0) := by
    unfold Config.lagCount
    fun_prop
  have hnon (N : ℤ → ℕ) : 0 ≤ (N 0:ℝ)*N 0 := by positivity
  have hval : (∫⁻ ω, Config.lagCount (X ω).occupation 0 0 ∂P) =
      ENNReal.ofReal (∫ N : ℤ → ℕ, (N 0:ℝ)*N 0 ∂Q) := by
    rw [ofReal_integral_eq_lintegral_ofReal (f:=fun N : ℤ → ℕ => (N 0:ℝ)*N 0) ((hL 0).integrable_mul (hL 0)) (.of_forall hnon)]
    have he : (fun N : ℤ → ℕ => ENNReal.ofReal ((N 0:ℝ)*N 0)) = fun N => Config.lagCount N 0 0 := by
      funext N
      simp [Config.lagCount,ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [he]
    exact (lintegral_map hlag (Config.measurable_occupation.comp hX)).symm
  have hsq := uncentered_pair Q hL (occupation_expectation hX hu hl) 0
  rw [Work2.occupationCov_zero Q (hL 0)] at hsq
  rw [mean_rawPairs hX hs hl {0},tsum_eq_single (0:ℤ)]
  · simp only [Config.gapIndicator,Int.cast_zero,zero_div,mem_singleton_iff,if_pos rfl,one_mul,hval]
    simp only [ite_true,one_mul]
    rw [← ENNReal.ofReal_ofNat (n:=2), ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
    congr 1
    unfold collision
    change _ = 1 + 2 * ∫ N, (Work2.falling2 (N 0):ℝ) ∂Q
    linarith
  · intro j hj
    simp [Config.gapIndicator,hj]

#print axioms raw_zero_mass_eq_one_add_collision
#print axioms collision_bounds_from_pair_matches
end Work2.Model
