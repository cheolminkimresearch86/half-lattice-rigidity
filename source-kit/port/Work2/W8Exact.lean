module

public import Work2.W8ExactAtoms
public import Work2.W8ExactCutoffBounds
public import Work2.W8ExactPairing
public import Work2.W8ExactPhase

@[expose] public section

/-! Printed Section 5 of version 0.9.4, from the two-, three-, and four-occurrence hypotheses. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set SchwartzMap
open scoped FourierTransform ContDiff
namespace Work2.W8
open Model Windows Cutoffs
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Config}

/-- Positive edge-minus-inner comparison in the actual conditional process. -/
theorem conditional_two_cutoffs (hX : Measurable X) (hs : Stationary P X)
    (hu : UnitIntensity P X) (hm : LocalMoment P X 4)
    (hl : ∀ᵐ outcome ∂P, (X outcome).LatticeSupported)
    (h₂ : Matches P X 2) (h₃ : Matches P X 3) (h₄ : Matches P X 4)
    (hp : P (unitEvent X) ≠ 0)
    {γ : ℝ} (hg : 0 < γ) (hg' : γ < 1/8) (K : Cutoffs.Kernel γ) (hk : ContDiff ℝ ∞ K.density) :
    let E := unitEvent X
    let a := (factorialPairReduced (cond P E) X).real {0}
    let v := pairReferenceValue (physicalTest K hk (1/2-2*γ))
    0 ≤ P.real E*(a-v+4*γ) ∧ P.real E*(a-v+4*γ) ≤ 4*γ := by
  let E := unitEvent X
  let ν := cond P E
  letI : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite hp (measure_ne_top _ _)
  let fe := physicalTest K hk (1/2)
  let fi := physicalTest K hk (1/2-2*γ)
  let f := differenceTest K hk
  let b := difference K
  let κ := factorialPairReduced ν X
  have hst : Stationary ν X := stationary_unitEvent hX hs
  have hm₂ : LocalMoment P X 2 := hm.lower hX (by decide)
  have hm₃ : LocalMoment P X 3 := hm.lower hX (by decide)
  have hcm : LocalMoment ν X 2 := localMoment_cond hp hm₂
  have hc := pair_covariance_from_matches hX hs hu hm₂ hl h₂
  have hY (i : ℕ) : MemLp (centeredOccupation i) 2 (occupationLaw P X) := by
    letI := occupationLaw_probability hX (P:=P)
    exact (occupation_memLp_two hX hm₃ i).sub (memLp_const _)
  have hcu : UnitIntensity ν X := unit_intensity_conditioned hX hs hu hl hY hc hp
  have hF : inverseWeight b = f := inverse_to_difference K hk
  have hpos : 0 ≤ b := difference_nonneg K hg.le
  have hb := difference_integrable K
  have hI : Integrable (inverseWeight b) (reducedPairMeasure P X) := hF ▸ integrable_schwartz_reducedPair hX hs hm₂ f
  have hIP : Integrable (inverseWeight b) (reducedPairMeasure ν X) := hF ▸ integrable_schwartz_reducedPair hX hst hcm f
  have HP := pairing_nonneg hX hst hcm hb hIP hpos
  have HC (hn : P Eᶜ ≠ 0) : 0 ≤ pairing (reducedPairMeasure (cond P Eᶜ) X) b := by
    have hs' := stationary_unitEvent_compl hX hs
    have hm' := localMoment_cond hn hm₂
    exact pairing_nonneg hX hs' hm' hb (hF ▸ integrable_schwartz_reducedPair hX hs' hm' f) hpos
  have H := weighted_pairing_bounds hX (measurable_unitEvent hX) b hI HP HC
  have HU := raw_match_strict hX hs hu hm₂ h₂ f b hF (show 1/2+γ<1 by linarith) (differenceTest_band K hk hg.le)
  have heval : (∫ x, fe x ∂κ) = (κ.real {0}:ℂ) := by
    apply integrate_cardinal hX
    intro k; rw [physicalTest_apply]; exact edge_cardinal K _
  have fiB : tsupport (𝓕 (fi : ℝ → ℂ)) ⊆ Icc (-(1/2-γ)) (1/2-γ) := by
    apply (physicalTest_band K hk _).trans; apply Icc_subset_Icc <;> linarith
  have hieval := conditional_factorial_match hX hs hu hm hl h₂ h₃ h₄ hp fi
    (by linarith : 1/2-γ<1/2) fiB (physicalTest_real K hk _) (integrable_schwartz_factorial hX hst hcm fi)
  have hpair : pairing (reducedPairMeasure ν X) b = κ.real {0} - pairReferenceValue fi + 4*γ := by
    rw [pairing_eq_factorial hX hst hcu hcm f b hF]
    change ((∫ u, fe u-fi u ∂κ) + differenceTest K hk 0).re = _
    rw [integral_sub (integrable_schwartz_factorial hX hst hcm fe) (integrable_schwartz_factorial hX hst hcm fi),
      heval,difference_zero_value K hk hg',Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re,hieval]
  change 0 ≤ P.real E*(κ.real {0}-pairReferenceValue fi+4*γ) ∧ _ ≤ _
  change 0 ≤ P.real E*pairing (reducedPairMeasure ν X) b ∧ _ ≤ _ at H
  rw [hpair, HU] at H
  exact ⟨H.1,H.2.trans (sine_pairing_difference_le K hk hg.le hg')⟩

theorem conditional_collision_quarter (hX : Measurable X) (hs : Stationary P X)
    (hu : UnitIntensity P X) (hm : LocalMoment P X 4)
    (hl : ∀ᵐ outcome ∂P, (X outcome).LatticeSupported)
    (h₂ : Matches P X 2) (h₃ : Matches P X 3) (h₄ : Matches P X 4)
    (hp : P (unitEvent X) ≠ 0) :
    (factorialPairReduced (cond P (unitEvent X)) X).real {0} = 1/4 := by
  apply quarter_from_sandwich (ENNReal.toReal_pos hp (measure_ne_top P _))
  intro γ hγ hγ'
  let K := smoothKernel γ hγ
  have hk := smoothKernel_smooth hγ
  exact ⟨_,inner_reference_value K hk hγ.le hγ', conditional_two_cutoffs hX hs hu hm hl h₂ h₃ h₄ hp hγ hγ' K hk⟩

theorem collision_quarter_printed (hX : Measurable X) (hs : Stationary P X)
    (hu : UnitIntensity P X) (hm : LocalMoment P X 4)
    (hl : ∀ᵐ outcome ∂P, (X outcome).LatticeSupported)
    (h₂ : Matches P X 2) (h₃ : Matches P X 3) (h₄ : Matches P X 4) :
    collision (occupationLaw P X) = P.real (unitEvent X)/4 := by
  have hm₃ : LocalMoment P X 3 := hm.lower hX (by decide)
  rw [←collision_atom hX hs hu hm₃ hl, zero_atom_cond hX (measurable_unitEvent hX) (off_event_simple hX hs hu hm₃ hl h₃)]
  by_cases hp : P (unitEvent X) = 0
  · simp [measureReal_def,hp]
  · rw [conditional_collision_quarter hX hs hu hm hl h₂ h₃ h₄ hp]; ring

theorem half_lattice_simplicity_printed : TheoremOneTarget P X := by
  intro hX hs hu hm hl h₂ h₃ h₄
  let Q := occupationLaw P X
  let c := collision Q
  let p := P.real (unitEvent X)
  letI : IsProbabilityMeasure Q := occupationLaw_probability hX
  have hm₃ : LocalMoment P X 3 := hm.lower hX (by decide)
  have hc := pair_covariance_from_matches hX hs hu (hm.lower hX (show 2≤4 by decide)) hl h₂
  have hq (i : ℕ) : MemLp (centeredOccupation i) 2 Q := (occupation_memLp_two hX hm₃ i).sub (memLp_const _)
  have hlow := parity_lower_printed hq hc
  have hE : Q.real (vacant 1 ∪ vacant 0) = p := by
    rw [measureReal_def,show Q (vacant 1 ∪ vacant 0) = _ from Measure.map_apply
      (Config.measurable_occupation.comp hX) ((measurableSet_vacant 1).union (measurableSet_vacant 0))]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hl] with outcome hω
    exact (Config.unitSupported_iff_vacant _ hω).symm
  rw [hE] at hlow
  have hvalue : c = p/4 := collision_quarter_printed hX hs hu hm hl h₂ h₃ h₄
  have hz : c=0 := (spectral_scalar_closure c p measureReal_nonneg (by linarith) hvalue).2
  have hsi := simple_of_collision_zero hX hs hm₃ hl hz
  refine ⟨hsi,pairConclusion_of_reference hX hs hl hsi ?_⟩
  have hcov' : PairCovarianceFormula Q 0 := hz ▸ hc
  have hn (n:ℕ) : occupationCov Q (n:ℤ) = referenceCov (n:ℤ) := by
    simpa [occupationCov,referenceCov,centeredOccupation,siteFluctuation,eq_comm] using! hcov' 0 n
  intro j
  have hcov : occupationCov Q j = referenceCov j := by
    obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg j
    · exact hn n
    · rw [occupationCov_even Q (occupationLaw_invariant hX hs),hn]; simp [referenceCov,halfSine_neg]
  have he := uncentered_pair Q (occupation_memLp_two hX hm₃) (occupation_expectation hX hu hl) j
  change (∫ N : ℤ → ℕ, (N 0:ℝ)*N j ∂P.map (Config.occupation ∘ X))-1/4 = _ at he
  have hF : Measurable (fun N : ℤ → ℕ => (N 0:ℝ)*N j) := by fun_prop
  rw [integral_map (Config.measurable_occupation.comp hX).aemeasurable hF.aestronglyMeasurable] at he
  exact he.trans hcov

#print axioms conditional_two_cutoffs
#print axioms conditional_collision_quarter
#print axioms collision_quarter_printed
#print axioms half_lattice_simplicity_printed
end Work2.W8
