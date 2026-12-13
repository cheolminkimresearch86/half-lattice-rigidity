module

public import Work2.AlternatingPlane

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! The physical one-variable slices of a compactly bandlimited product
coordinate test have their Fourier support in the corresponding projection. -/
noncomputable section
open MeasureTheory Set SchwartzMap
open scoped FourierTransform RealInnerProductSpace
namespace Work2.Model

def axis {n : ℕ} (i : Fin n) : ℝ →L[ℝ] Coordinates n :=
  ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) i

theorem axis_anti {n : ℕ} (i : Fin n) : AntilipschitzWith 1 (axis i) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  simpa [axis,ContinuousLinearMap.single_apply] using dist_le_pi_dist (axis i x) (axis i y) i

def coordinateSlice {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (i : Fin n) (z : Coordinates n) :
    SchwartzMap ℝ ℂ :=
  compCLMOfAntilipschitz ℂ (axis i).hasTemperateGrowth (axis_anti i) (translated F z)

theorem coordinateSlice_apply {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (i : Fin n)
    (z : Coordinates n) (t : ℝ) : coordinateSlice F i z t = F ((Pi.single i t) + z) := rfl

theorem coordinateSlice_support {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ)
    (i : Fin n) (z : Coordinates n) (hK : IsCompact (tsupport (fourier F))) :
    tsupport (𝓕 (coordinateSlice F i z : ℝ → ℂ)) ⊆ (fun ξ => ξ i) '' tsupport (fourier F) := by
  let T := translated F z
  have ht := translated_support F z
  have hk := hK.of_isClosed_subset (isClosed_tsupport _) ht
  let A := (coordEquiv n).symm.toContinuousLinearMap.comp (axis i)
  let TE := compCLMOfContinuousLinearEquiv ℂ (coordEquiv n) T
  have hA (x : ℝ) : coordEquiv n (A x) = axis i x := by
    exact (coordEquiv n).apply_symm_apply (axis i x)
  have hp : (fun x : ℝ => TE (A x)) = coordinateSlice F i z := by
    funext x
    change T (coordEquiv n (A x)) = _
    rw [hA]
    rfl
  have hAdj (ξ : EuclideanCoordinates n) : A.adjoint ξ = coordEquiv n ξ i := by
    apply ext_inner_left ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [PiLp.inner_apply, A, axis, coordEquiv, ContinuousLinearMap.single_apply,
      Pi.single_apply, real_inner_comm]
  have hKE : IsCompact (tsupport (𝓕 (TE : EuclideanCoordinates n → ℂ))) := by
    change IsCompact (tsupport (𝓕 (fun t : EuclideanCoordinates n => T (coordEquiv n t))))
    rw [coordinate_support]
    exact (coordEquiv n).toHomeomorph.isCompact_preimage.mpr hk
  have h := fourier_pullback_support A TE (hp ▸ (coordinateSlice F i z).integrable) hKE
  rw [hp] at h
  intro ξ hξ
  obtain ⟨η,hη,rfl⟩ := h hξ
  refine ⟨coordEquiv n η, ht ?_, (hAdj η).symm⟩
  change η ∈ tsupport (𝓕 (fun t : EuclideanCoordinates n => T (coordEquiv n t))) at hη
  rwa [coordinate_support] at hη

#print axioms coordinateSlice_apply
#print axioms coordinateSlice_support
end Work2.Model
