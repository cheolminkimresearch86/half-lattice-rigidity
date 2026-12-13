module

public import Work2.OrderTwo
public import Work2.TripleMatched
public import Work2.TriangleClosure

@[expose] public section

/-! Lemma 1 and the ergodic simplicity corollary directly from strict
factorial matching on the physical, real-stationary counting process. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
open Work2.Windows
namespace Work2.Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem zero_triangle_from_matches (hX : Measurable X) (hs : Stationary P X)
    (hu : UnitIntensity P X) (hm : LocalMoment P X 3)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (hmatch : Matches P X 3) :
    HasSum (Work2.triangleTerm (occupationLaw P X)) 0 := by
  let d := fun n : ℕ => 1 / ((n:ℝ)+2)
  let r := fun n : ℕ => 1 - d n
  let ε := fun n : ℕ => d n / 4
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hsmall (n : ℕ) : d n ≤ 1/2 := by
    dsimp [d]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hd0 : Tendsto d atTop (𝓝 0) := by
    simp only [d, one_div]
    exact (tendsto_atTop_add_const_right _ (2:ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hr (n : ℕ) : 1/2 ≤ r n := by dsimp [r]; linarith [hsmall n]
  apply Work2.hasSum_triangle_of_regularized_matches (occupationLaw P X)
    (occupationLaw_invariant hX hs) (occupationLaw_moment hX hm)
    (r:=r) (ε:=ε) (χ:=cutoffPlane) (B:=1)
    (by simpa [r] using (tendsto_const_nhds (x:=(1:ℝ))).sub hd0) hr
    (by simpa [ε] using hd0.div_const 4)
  · exact ((Complex.continuous_re.comp bandCutoff.continuous).comp continuous_fst).mul
      ((Complex.continuous_re.comp bandCutoff.continuous).comp continuous_snd)
  · simp [cutoffPlane,bandCutoff_zero]
  · intro z
    rw [cutoffPlane,abs_mul]
    apply mul_le_one₀ _ (abs_nonneg _)
    · exact (Complex.abs_re_le_norm _).trans (bandCutoff_norm_le_one _)
    · exact (Complex.abs_re_le_norm _).trans (bandCutoff_norm_le_one _)
  · intro n
    exact regularized_triple_matches hX hu hs hl hm hmatch (hr n)
      (by dsimp [ε]; exact div_pos (hd n) (by norm_num))
      (by dsimp [r,ε]; linarith [hd n])

theorem half_lattice_confinement (hX : Measurable X) (hs : Stationary P X)
    (hu : UnitIntensity P X) (hm : LocalMoment P X 3)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (hmatch : Matches P X 3) :
    ∀ᵐ N ∂occupationLaw P X, (∀ i, N i ≤ 2) ∧
      (∀ i j : ℤ, 2 ≤ N i → (j-i)%2 = 1 → N j = 0) :=
  Work2.ae_confinement_of_triangle (occupationLaw P X) (occupationLaw_invariant hX hs)
    (zero_triangle_from_matches hX hs hu hm hl hmatch) (occupationLaw_moment hX hm)

/-- Corollary 2. The only moment assumption is local third moment; only strict
second and third occurrence correlations are used. -/
theorem ergodic_half_lattice_simplicity [IsProbabilityMeasure P] (hX : Measurable X)
    (hs : Stationary P X) (he : RealErgodic P X) (hu : UnitIntensity P X)
    (hm : LocalMoment P X 3) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported)
    (h₂ : Matches P X 2) (h₃ : Matches P X 3) : ∀ᵐ ω ∂P, (X ω).Simple :=
  real_ergodic_of_triple hX hs he hu hm hl h₂ (zero_triangle_from_matches hX hs hu hm hl h₃)

theorem conclusions_of_conditional_variance [IsProbabilityMeasure P] (hX : Measurable X)
    (hs : Stationary P X) (hu : UnitIntensity P X) (h₄ : LocalMoment P X 4)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (hm₂ : Matches P X 2) (hm₃ : Matches P X 3)
    (hv : (occupationLaw P X) (vacant 1) ≠ 0 →
      ProbabilityTheory.variance (occupationNat 0) (ProbabilityTheory.cond (occupationLaw P X) (vacant 1)) = 1/4) :
    (∀ᵐ ω ∂P, (X ω).Simple) ∧ PairConclusion P X :=
  conclusions_of_triple_and_conditional_variance hX hs hu h₄ hl hm₂
    (zero_triangle_from_matches hX hs hu (h₄.lower hX (by decide)) hl hm₃) hv

#print axioms zero_triangle_from_matches
#print axioms half_lattice_confinement
#print axioms ergodic_half_lattice_simplicity
#print axioms conclusions_of_conditional_variance
end Work2.Model
