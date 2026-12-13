module

public import Mathlib.Analysis.Fourier.Inversion
public import Work2.SmoothSchwartz
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Work2.Averages
public import Work2.Model
public import Mathlib.Tactic

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Fourier support of a pullback to a linear subspace. Fourier duality with
compactly supported smooth tests avoids any choice of coordinates on fibers. -/

noncomputable section
open MeasureTheory Filter Set SchwartzMap
open scoped RealInnerProductSpace FourierTransform Real Topology ContDiff

namespace Work2

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Testing a Fourier transform on a linear subspace is dual to evaluating
the frequency test at the adjoint map. The pullback must be integrable. -/
theorem fourier_pullback_pairing (A : V →L[ℝ] U) (F : SchwartzMap U ℂ)
    (hg : Integrable (fun x => F (A x))) (φ : SchwartzMap V ℂ) :
    (∫ η, 𝓕 (fun x => F (A x)) η * φ η) =
      ∫ ξ, 𝓕 (F : U → ℂ) ξ * φ (A.adjoint ξ) := by
  have hfirst := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    (L := innerₗ V) Real.continuous_fourierChar continuous_inner hg φ.integrable
  have hfirst' : (∫ η, 𝓕 (fun x => F (A x)) η * φ η) = ∫ x, F (A x) * 𝓕 (φ : V → ℂ) x := by
    simpa only [Real.instFourierTransform, smul_eq_mul, flip_innerₗ] using! hfirst
  rw [hfirst']
  let B : U →ₗ[ℝ] V →ₗ[ℝ] ℝ := -(innerₗ U).compl₂ A.toLinearMap
  have hB : Continuous (fun z : U × V => B z.1 z.2) :=
    (continuous_fst.inner (A.continuous.comp continuous_snd)).neg
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    (L := B) Real.continuous_fourierChar hB ((fourierTransformCLM ℝ F).integrable)
    ((fourierTransformCLM ℝ φ).integrable)
  have hleft (x : V) : VectorFourier.fourierIntegral Real.fourierChar volume B (𝓕 (F : U → ℂ)) x =
      F (A x) := by
    change 𝓕⁻ (𝓕 (F : U → ℂ)) (A x) = F (A x)
    exact congrFun (F.continuous.fourierInv_fourier_eq F.integrable (fourierTransformCLM ℝ F).integrable) _
  have hright (ξ : U) :
      VectorFourier.fourierIntegral Real.fourierChar volume B.flip (𝓕 (φ : V → ℂ)) ξ = φ (A.adjoint ξ) := by
    rw [← congrFun (φ.continuous.fourierInv_fourier_eq φ.integrable (fourierTransformCLM ℝ φ).integrable)
      (A.adjoint ξ)]
    rw [Real.fourierInv_eq]
    unfold VectorFourier.fourierIntegral
    congr 1
    funext x
    simp [B, A.adjoint_inner_right, real_inner_comm]
  simpa only [fourierTransformCLM_apply, SchwartzMap.fourier_coe, smul_eq_mul, hleft, hright] using hflip

/-- Compact frequency support of a Schwartz function projects under the
adjoint of a linear inclusion. This also applies to coordinate diagonals. -/
theorem fourier_pullback_support (A : V →L[ℝ] U) (F : SchwartzMap U ℂ)
    (hg : Integrable (fun x => F (A x))) (hK : IsCompact (tsupport (𝓕 (F : U → ℂ)))) :
    tsupport (𝓕 (fun x => F (A x))) ⊆ A.adjoint '' tsupport (𝓕 (F : U → ℂ)) := by
  let K := A.adjoint '' tsupport (𝓕 (F : U → ℂ))
  have hc : IsClosed K := (hK.image A.adjoint.continuous).isClosed
  let T := 𝓕 (fun x => F (A x))
  have ht : Continuous T := VectorFourier.fourierIntegral_continuous
    (L := innerₗ V) Real.continuous_fourierChar continuous_inner hg
  have hu := hc.isOpen_compl
  have hae : ∀ᵐ x ∂volume, x ∈ Kᶜ → T x = 0 := by
    apply hu.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (ht.locallyIntegrable.locallyIntegrableOn _)
    intro g hgc hgs hU
    let φ := schwartzOfCompactSmooth (fun x => (g x : ℂ)) (Complex.ofRealCLM.contDiff.comp hgc)
      (hgs.comp_left Complex.ofReal_zero)
    have hzero : ∀ ξ, 𝓕 (F : U → ℂ) ξ * φ (A.adjoint ξ) = 0 := by
      intro ξ
      by_cases h : ξ ∈ tsupport (𝓕 (F : U → ℂ))
      · have hx : A.adjoint ξ ∈ K := ⟨ξ,h,rfl⟩
        have hφ := image_eq_zero_of_notMem_tsupport (fun h₁ => hU h₁ hx)
        change 𝓕 (F : U → ℂ) ξ * (g (A.adjoint ξ) : ℂ) = 0
        simp [hφ]
      · simp [image_eq_zero_of_notMem_tsupport h]
    calc
      _ = ∫ x, T x * φ x := by
        congr 1
        funext x
        change g x • T x = T x * (g x : ℂ)
        rw [Complex.real_smul, mul_comm]
      _ = _ := (fourier_pullback_pairing A F hg φ).trans (by simp [hzero])
  have heq : EqOn T (fun _ => 0) Kᶜ := Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' hu.measurableSet).mpr hae) hu ht.continuousOn continuousOn_const
  refine closure_minimal ?_ hc
  intro x hx
  classical
  exact Classical.byContradiction (fun h => hx (heq h))

#print axioms Work2.schwartzOfCompactSmooth
#print axioms Work2.fourier_pullback_pairing
#print axioms Work2.fourier_pullback_support

abbrev EuclideanCoordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev coordEquiv (n : ℕ) : EuclideanCoordinates n ≃L[ℝ] Model.Coordinates n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)

/-- The Euclidean Fourier transform in Mathlib agrees with the Fourier
integral explicitly written in the process model, including the sign, 2π
and Lebesgue measure normalization. -/
theorem coordinates_fourier {n : ℕ} (f : Model.Coordinates n → ℂ) (ξ : EuclideanCoordinates n) :
    𝓕 (fun x : EuclideanCoordinates n => f (coordEquiv n x)) ξ = Model.fourier f (coordEquiv n ξ) := by
  rw [Real.fourier_eq', Model.fourier]
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp']
  congr 1
  funext x
  simp [PiLp.inner_apply, smul_eq_mul, mul_comm, coordEquiv, MeasurableEquiv.toLp]
  exact mul_comm _ _

theorem coordinate_support {n : ℕ} (f : Model.Coordinates n → ℂ) :
    tsupport (𝓕 (fun x : EuclideanCoordinates n => f (coordEquiv n x))) =
        (coordEquiv n) ⁻¹' tsupport (Model.fourier f) := by
  rw [show 𝓕 (fun x : EuclideanCoordinates n => f (coordEquiv n x)) =
      (Model.fourier f) ∘ coordEquiv n from funext (coordinates_fourier f)]
  exact ((coordEquiv n).toHomeomorph.preimage_closure (Function.support (Model.fourier f))).symm

private def euclideanDiagonal {n m : ℕ} (b : Fin n → Fin m) : EuclideanCoordinates m →L[ℝ] EuclideanCoordinates n :=
  (coordEquiv n).symm.toContinuousLinearMap.comp
    ((labelDiagonal b).comp (coordEquiv m).toContinuousLinearMap)

private theorem euclideanDiagonal_adjoint {n m : ℕ} (b : Fin n → Fin m) (ξ : EuclideanCoordinates n) :
    (euclideanDiagonal b).adjoint ξ =
      (coordEquiv m).symm (fun j => ∑ i, if b i = j then ξ i else 0) := by
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  simpa [PiLp.inner_apply, euclideanDiagonal, coordEquiv, labelDiagonal, mul_comm] using
    (labelDiagonal_pairing b (fun j => x j) (fun i => ξ i)).symm

/-- Full identification-diagonal closure for the actual manuscript strict
Schwartz test class. The new frequencies stay in the block-sum image. -/
theorem strictTest_restrictLabels {n m : ℕ} (b : Fin n → Fin m) (onto : Function.Surjective b)
    (F : SchwartzMap (Model.Coordinates n) ℂ) (hF : Model.StrictTest F) :
    Model.StrictTest (restrictLabels b onto F) := by
  let G := restrictLabels b onto F
  let S : SchwartzMap (EuclideanCoordinates n) ℂ := compCLMOfContinuousLinearEquiv ℂ (coordEquiv n) F
  let A := euclideanDiagonal b
  have hk : IsCompact (tsupport (𝓕 (S : EuclideanCoordinates n → ℂ))) := by
    change IsCompact (tsupport (𝓕 (fun x : EuclideanCoordinates n => F (coordEquiv n x))))
    rw [coordinate_support]
    exact (coordEquiv n).toHomeomorph.isCompact_preimage.mpr hF.1
  have hg : Integrable (fun x : EuclideanCoordinates m => S (A x)) :=
    (compCLMOfContinuousLinearEquiv ℂ (coordEquiv m) G).integrable
  have hs := fourier_pullback_support A S hg hk
  change tsupport (𝓕 (fun x : EuclideanCoordinates m => G (coordEquiv m x))) ⊆
    A.adjoint '' tsupport (𝓕 (fun x : EuclideanCoordinates n => F (coordEquiv n x))) at hs
  rw [coordinate_support, coordinate_support] at hs
  obtain ⟨hcomp, hband⟩ := labelFrequencyImage_compact_strict b hF.1 (fun ξ hξ => hF.2 hξ)
  have hsub : tsupport (Model.fourier G) ⊆
      (fun (ξ : Model.Coordinates n) j => ∑ i, if b i = j then ξ i else 0) ''
        tsupport (Model.fourier F) := by
    intro η hη
    have he : (coordEquiv m).symm η ∈ (coordEquiv m) ⁻¹' tsupport (Model.fourier G) := hη
    obtain ⟨ξ,hξ,hx⟩ := hs he
    refine ⟨coordEquiv n ξ,hξ,?_⟩
    rw [show A.adjoint ξ = _ from euclideanDiagonal_adjoint b ξ] at hx
    exact (coordEquiv m).symm.injective hx
  exact ⟨hcomp.of_isClosed_subset isClosed_closure hsub, fun η hη => hband η (hsub hη)⟩

#print axioms Work2.coordinates_fourier
#print axioms Work2.strictTest_restrictLabels

end Work2
