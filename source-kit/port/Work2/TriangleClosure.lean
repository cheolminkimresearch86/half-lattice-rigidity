module

public import Work2.SineReference
public import Work2.TripleMoments

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! From normalized anchored factorial matches for the regularized tests to both
simultaneous almost-sure confinement conclusions, including the infinite-sum convergence. -/

open MeasureTheory Filter Set
open scoped Topology

namespace Work2

theorem realTriple_grid (j k : ℤ) :
    realTriple 1 ((j:ℝ)/2,(k:ℝ)/2) = triangleKernel halfSine 0 j k := by
  have hs : sineKernel ((j:ℝ)/2 - (k:ℝ)/2) = sineKernel ((k:ℝ)/2 - (j:ℝ)/2) := by
    rw [← sineKernel_neg ((k:ℝ)/2 - (j:ℝ)/2)]
    congr 1; ring
  simp [realTriple, triangleKernel,halfSine,sub_div,hs]

theorem hasSum_triangle_of_regularized_matches (Q : Measure (ℤ → ℕ))
    (hs : ∀ i : ℤ, MeasurePreserving (Windows.siteShift i) Q Q)
    (h₃ : ∀ i : ℤ, Integrable (fun N : ℤ → ℕ => (N i:ℝ)^3) Q)
    {r ε : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1)) (hr' : ∀ n, 1/2 ≤ r n)
    (he : Tendsto ε atTop (𝓝 0)) {χ : ℝ × ℝ → ℝ} (hc : Continuous χ) (hχ : χ 0 = 1)
    {B : ℝ} (hB : ∀ z, |χ z| ≤ B)
    (hmatch : ∀ n, 2*(∑' j : ℤ × ℤ, cutoffTriple (r n) (ε n) χ (GridX j.1,GridX j.2) *
      ∫ N, (anchoredTripleCount N j.1 j.2:ℝ) ∂Q) =
      ∫ z : ℝ × ℝ, cutoffTriple (r n) (ε n) χ z * referenceThree z) :
    HasSum (triangleTerm Q) 0 := by
  let A := fun j : ℤ × ℤ => ∫ N, (anchoredTripleCount N j.1 j.2:ℝ) ∂Q
  let D := 3 * ∫ N, (N 0:ℝ)^3 ∂Q
  have hA (j : ℤ × ℤ) : |A j| ≤ D := anchoredTriple_mean_bound Q hs h₃ _ _
  have hA' (j : ℤ × ℤ) : |2*A j| ≤ 2*D := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [hA j]
  have hout := transfer_triple_cutoff hr hr' he hc hχ hB referenceThree_measurable
    abs_referenceThree_le hA' (fun n => ?_)
  case refine_1 =>
    rw [← hmatch, ← tsum_mul_left]
    exact tsum_congr fun j => by dsimp [A]; ring
  rw [show (∫ z : ℝ × ℝ, realTriple 1 z * referenceThree z) = 0 from continuous_sine_triple_integral_zero] at hout
  have ht (j : ℤ × ℤ) : realTriple 1 (GridX j.1,GridX j.2) * (2*A j) =
      2*triangleTerm Q j := by rw [realTriple_grid]; unfold triangleTerm; dsimp only [A]; ring
  simp_rw [ht, tsum_mul_left] at hout
  have hsumm : Summable (triangleTerm Q) := by
    apply Summable.of_norm_bounded (summable_tripleEnvelope.mul_left (8*D))
    intro j
    change ‖triangleKernel halfSine 0 j.1 j.2 * A j‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, ← realTriple_grid]
    have hf : |realTriple 1 (GridX j.1,GridX j.2)| ≤ 8*tripleEnvelope (GridX j.1) (GridX j.2) :=
      abs_scaled_triangle_le 1 _ _ (by norm_num)
    calc
      _ ≤ (8*tripleEnvelope (GridX j.1) (GridX j.2))*D :=
        mul_le_mul hf (hA j) (abs_nonneg _) ((abs_nonneg _).trans hf)
      _ = _ := by ring
  have hz : ∑' j, triangleTerm Q j = 0 := by linarith
  simpa only [hz] using hsumm.hasSum

#print axioms Work2.realTriple_grid
#print axioms Work2.hasSum_triangle_of_regularized_matches

end Work2
