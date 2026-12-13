module

public import Work2.PairProduct
public import Work2.SquareTest
public import Work2.TripleSupport
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public section
set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set SchwartzMap
open scoped FourierTransform
namespace Work2.Model

/-- From absolute coordinates to an anchor and its two displacements. -/
def tripleCoordinates : Coordinates 3 ≃L[ℝ] ℝ × (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0, x 1 - x 0, x 2 - x 0)
      invFun := fun z => ![z.1, z.1+z.2.1, z.1+z.2.2]
      left_inv := by intro x; funext i; fin_cases i <;> simp
      right_inv := by intro z; simp
      map_add' := by intro x y; ext <;> simp <;> ring
      map_smul' := by intro t x; ext <;> simp <;> ring }

def anchoredTriple (w g : SchwartzMap ℝ ℂ) : SchwartzMap (Coordinates 3) ℂ :=
  compCLMOfContinuousLinearEquiv ℂ tripleCoordinates (externalProduct w (externalProduct g g))

@[simp] theorem anchoredTriple_apply (w g : SchwartzMap ℝ ℂ) (x : Coordinates 3) :
    anchoredTriple w g x = w (x 0) * (g (x 1 - x 0) * g (x 2 - x 0)) := rfl

private def tripleGapMap : Coordinates 3 ≃L[ℝ] Coordinates 3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => ![x 0,x 1-x 0,x 2-x 0]
      invFun := fun x => ![x 0,x 1+x 0,x 2+x 0]
      left_inv := by intro x; funext i; fin_cases i <;> simp
      right_inv := by intro x; funext i; fin_cases i <;> simp
      map_add' := by intro x y; funext i; fin_cases i <;> simp <;> ring
      map_smul' := by intro t x; funext i; fin_cases i <;> simp <;> ring }
private def tripleGapFreq (ξ : Coordinates 3) : Coordinates 3 := ![ξ 0 - ξ 1 - ξ 2, ξ 1, ξ 2]

theorem bandwidth_anchoredTriple (w g : SchwartzMap ℝ ℂ) {B ε : ℝ}
    (hw : tsupport (𝓕 (w : ℝ → ℂ)) ⊆ Icc (-B) B) (hg : tsupport (𝓕 (g : ℝ → ℂ)) ⊆ Icc (-ε) ε) :
    tsupport (fourier (anchoredTriple w g)) ⊆ {ξ | ∑ i, |ξ i| ≤ B + 4*ε} := by
  let K : Fin 3 → SchwartzMap ℝ ℂ := ![w,g,g]
  have hwc := isCompact_Icc.of_isClosed_subset isClosed_closure hw
  have hgc := isCompact_Icc.of_isClosed_subset isClosed_closure hg
  have hkc : ∀ i, IsCompact (tsupport (𝓕 (K i : ℝ → ℂ))) := by
    intro i; fin_cases i <;> first | exact hwc | exact hgc
  obtain ⟨G,hG,hs⟩ := Work2.exists_bandlimited_tensor K hkc
  have hp (x ξ : Coordinates 3) :
      ∑ i, tripleGapMap x i * ξ i = ∑ j, x j * tripleGapFreq ξ j := by
    simp [tripleGapMap, tripleGapFreq, Fin.sum_univ_succ]; ring
  have ht : (fun x => G (tripleGapMap x)) = (anchoredTriple w g : Coordinates 3 → ℂ) := by
    funext x
    rw [hG]
    simp [K, tripleGapMap, Fin.prod_univ_succ]
  have hi : Integrable (fun x => G (tripleGapMap x)) := ht ▸ (anchoredTriple w g).integrable
  have hk := (isCompact_univ_pi hkc).of_isClosed_subset isClosed_closure hs
  have sub := Work2.coordinate_pullback_support tripleGapMap.toContinuousLinearMap _ hp G hi hk
  change tsupport (fourier (fun x => G (tripleGapMap x))) ⊆ _ at sub
  rw [ht] at sub
  intro η hη
  obtain ⟨ξ,hξ,rfl⟩ := sub hη
  have h0 : |ξ 0| ≤ B := abs_le.mpr (hw (hs hξ 0 trivial))
  have h1 : |ξ 1| ≤ ε := abs_le.mpr (hg (hs hξ 1 trivial))
  have h2 : |ξ 2| ≤ ε := abs_le.mpr (hg (hs hξ 2 trivial))
  change ∑ j, |tripleGapFreq ξ j| ≤ _
  simp [tripleGapFreq, Fin.sum_univ_succ]
  linarith [abs_sub (ξ 0) (ξ 1), abs_sub (ξ 0-ξ 1) (ξ 2)]

theorem tripleCoordinates_preserving :
    MeasurePreserving tripleCoordinates volume volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (0 : Fin 3)
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have ht := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_finTwoArrow ℝ)
  have hsh : MeasurePreserving
      (fun z : ℝ × (ℝ × ℝ) => (z.1, z.2.1-z.1, z.2.2-z.1)) volume volume := by
    apply (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun a (p : ℝ × ℝ) => (p.1-a,p.2-a))
    · unfold Function.uncurry; fun_prop
    · apply Filter.Eventually.of_forall
      intro a
      exact ((measurePreserving_sub_right (volume : Measure ℝ) a).prod
        (measurePreserving_sub_right (volume : Measure ℝ) a)).map_eq
  exact hsh.comp (ht.comp he)

theorem ref_regularized_anchoredTriple (w g : SchwartzMap ℝ ℂ) (r : ℝ) :
    (∫ x : Coordinates 3, Work2.regularizedTriple r (anchoredTriple w g) x * (sineDensity x : ℂ)) =
      (∫ u, w u) * ∫ z : ℝ × ℝ, (Work2.realTriple r z : ℂ) *
        (g z.1 * g z.2) * (sineDensity ![0,z.1,z.2] : ℂ) := by
  let e := tripleCoordinates.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume := tripleCoordinates_preserving
  rw [← (he.symm e).integral_comp e.symm.measurableEmbedding, ← integral_prod_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change Work2.regularizedTriple r (anchoredTriple w g) ![z.1,z.1+z.2.1,z.1+z.2.2] * _ = _
  have hd : sineDensity ![z.1,z.1+z.2.1,z.1+z.2.2] = sineDensity ![0,z.2.1,z.2.2] := by
    unfold sineDensity
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  simp only [Work2.regularizedTriple_apply, Work2.absoluteTriple, anchoredTriple_apply]
  change (Work2.realTriple r ((z.1+z.2.1)-z.1,(z.1+z.2.2)-z.1) : ℂ) *
    (w z.1 * (g ((z.1+z.2.1)-z.1) * g ((z.1+z.2.2)-z.1))) *
    (sineDensity ![z.1,z.1+z.2.1,z.1+z.2.2] : ℂ) = _
  simp [hd]
  ring
end Work2.Model
