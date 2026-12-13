module

public import Work2.PlanarCubature
public import Work2.FrequencySlice

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! The three-point reference cubature for every Schwartz test with compact
Fourier support in a strict rectangle. The test need not factor. -/
noncomputable section
open MeasureTheory Filter Set SchwartzMap
open scoped FourierTransform
namespace Work2

theorem sine_det_planar (F : SchwartzMap (Model.Coordinates 2) ℂ) {δ : ℝ} (hδ : δ<1)
    (hK : IsCompact (tsupport (Model.fourier F)))
    (hw : ∀ ξ ∈ tsupport (Model.fourier F), ∀ i, |ξ i| ≤ δ) :
    (∫ z : ℝ × ℝ, F ![z.1,z.2] * referenceThree z) =
      (1/4:ℂ) * ∑' k : ℤ × ℤ, F ![(k.1:ℝ)/2,(k.2:ℝ)/2] *
        referenceThree (((k.1:ℝ)/2),((k.2:ℝ)/2)) := by
  have hb (i : Fin 2) (z : Model.Coordinates 2) :
      tsupport (𝓕 (Model.coordinateSlice F i z : ℝ → ℂ)) ⊆ Icc (-δ) δ := by
    intro t ht
    obtain ⟨ξ,hξ,rfl⟩ := Model.coordinateSlice_support F i z hK ht
    exact abs_le.mp (hw _ hξ _)
  apply sine_det_planar_of_slices F hδ
  · intro y
    refine ⟨_,?_,hb 0 ![0,y]⟩
    intro x
    rw [Model.coordinateSlice_apply]
    congr 1
    funext i
    fin_cases i <;> simp [Pi.single_apply]
  · intro x
    refine ⟨_,?_,hb 1 ![x,0]⟩
    intro y
    rw [Model.coordinateSlice_apply]
    congr 1
    funext i
    fin_cases i <;> simp [Pi.single_apply]

#print axioms sine_det_planar
end Work2
