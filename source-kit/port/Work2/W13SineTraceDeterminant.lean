module

public import Work2.W13SineOrdinary

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! An explicit determinantal presentation of the ordinary mixed moment.
Every equality partition of argument labels contributes exactly one integral
against the factorial density for its quotient. The zero-label case is included. -/
noncomputable section
open MeasureTheory Finset Classical
open scoped FourierTransform
namespace Work2.Arithmetic
local instance instSetoidDetTrace (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _
local instance instQuotientDetTrace {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) :=
  Fintype.ofFinite _
variable {A B : Type*} [Fintype A] [Fintype B]

def sineOrdinaryDeterminant (g : A → SchwartzMap ℝ ℂ) : ℂ :=
  ∑ s : Setoid A, ∫ y : Quotient s → ℝ,
    (∏ i, g i (y (Quotient.mk s i))) * ((sineGram y).det : ℂ)

private theorem sine_gram_permutations [DecidableEq B] (J : (B → ℝ) → ℂ) (hJ : Integrable J) :
    (∫ y, J y * ((sineGram y).det : ℂ)) =
      ∑ σ : Equiv.Perm B, ((σ.sign:ℤ):ℂ) *
        ∫ y, J y * ∏ i, (sineKernel (y (σ i)-y i) : ℂ) := by
  let K := fun (σ : Equiv.Perm B) (y : B → ℝ) => ∏ i, (sineKernel (y (σ i)-y i) : ℂ)
  have hi (σ : Equiv.Perm B) : Integrable (fun y => J y * K σ y) := by
    have hc : Continuous (K σ) := by
      unfold K
      exact continuous_finsetProd _ fun i _ => Complex.continuous_ofReal.comp
        (continuous_sineKernel.comp ((continuous_apply _).sub (continuous_apply _)))
    refine hJ.norm.mono' (hJ.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    unfold K
    rw [norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro i _
    simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_sineKernel_le_one (y (σ i)-y i)
  have he (y : B → ℝ) : ((sineGram y).det : ℂ) =
      ∑ σ : Equiv.Perm B, ((σ.sign:ℤ):ℂ) * K σ y := by
    rw [Matrix.det_apply']
    push_cast
    rfl
  have hv (σ : Equiv.Perm B) (y : B → ℝ) : J y * (((σ.sign:ℤ):ℂ) * K σ y) =
      ((σ.sign:ℤ):ℂ) * (J y * K σ y) := by ring
  simp_rw [he, Finset.mul_sum, hv]
  rw [integral_finsetSum _ (fun σ _ => (hi σ).const_mul _)]
  simp_rw [integral_const_mul]
  rfl

theorem sine_ordinary_determinant_expansion (g : A → SchwartzMap ℝ ℂ)
    (hk : ∀ i, IsCompact (tsupport (𝓕 (g i : ℝ → ℂ)))) :
    sineOrdinaryDeterminant g =
      ∑ d : SineDiagram A, sineDiagramIntegral (fun i => (g i : ℝ → ℂ)) d := by
  let e := (Fintype.equivFin A).symm
  obtain ⟨F, he, _⟩ := exists_bandlimited_tensor (g ∘ e) (fun i => hk (e i))
  rw [sineOrdinaryDeterminant, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro s _
  let b := Quotient.mk s ∘ e
  have ho : Function.Surjective b := Quotient.mk_surjective.comp e.surjective
  let J := fun y : Quotient s → ℝ => ∏ i, g i (y (Quotient.mk s i))
  have hJ : Integrable J := by
    have hh : J = (restrictLabels b ho F : (Quotient s → ℝ) → ℂ) := by
      funext y
      rw [restrictLabels_apply, he]
      exact (Equiv.prod_comp e (fun i => g i (y (Quotient.mk s i)))).symm
    rw [hh]
    exact (restrictLabels b ho F).integrable
  exact sine_gram_permutations J hJ

theorem sine_ordinary_determinant_moment [DecidableEq A] (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ)
    (hb : ∀ i, 0 ≤ b i) (ht : ∑ i,b i < 2)
    (hs : ∀ i, tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i)) :
    sineOrdinaryDeterminant g =
      sineOrdinaryFrequencyMoment (fun i => ∫ y,g i y) (fun i => 𝓕 (g i : ℝ → ℂ)) :=
  (sine_ordinary_determinant_expansion g
    (fun i => isCompact_Icc.of_isClosed_subset isClosed_closure (hs i))).trans
      (sine_ordinary_moment b g hb ht hs)

theorem sine_ordinary_determinant_mixed_wick [DecidableEq A] (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ)
    (hb : ∀ i, 0 ≤ b i) (ht : ∑ i,b i < 2)
    (hs : ∀ i, tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i)) :
    sineOrdinaryDeterminant g =
      partialMatchingSum (fun i => ∫ y,g i y) (fun i => 𝓕 (g i : ℝ → ℂ)) :=
  (sine_ordinary_determinant_moment b g hb ht hs).trans
    (sine_ordinary_frequency_wick b _ _ hb ht (fun i => (subset_tsupport _).trans (hs i)))

#check sine_ordinary_determinant_mixed_wick
#print axioms sine_ordinary_determinant_expansion
#print axioms sine_ordinary_determinant_moment
#print axioms sine_ordinary_determinant_mixed_wick
end Work2.Arithmetic
