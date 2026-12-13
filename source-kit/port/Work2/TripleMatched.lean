module

public import Work2.TripleExpectation
public import Work2.TripleProduct
public import Work2.SineReference
public import Work2.AnchorBump

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! From strict third factorial correlation on the original real configuration to the
normalized, regularized real match on the gap plane. -/
noncomputable section
open MeasureTheory Set
open scoped FourierTransform
namespace Work2.Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

theorem summable_cutoffTriple_samples {r : ℝ} (hr : 1/2 ≤ r) (ε : ℝ) :
    Summable (fun u : ℤ × ℤ => ‖(cutoffTriple r ε cutoffPlane (GridX u.1,GridX u.2) : ℂ)‖) := by
  apply Summable.of_norm_bounded (summable_tripleEnvelope.mul_left (8:ℝ))
  intro u
  rw [Real.norm_of_nonneg (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs, cutoffTriple, abs_mul]
  have h (a : ℝ) : |(bandCutoff a).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (bandCutoff_norm_le_one _)
  have hχ (z : ℝ × ℝ) : |cutoffPlane z| ≤ 1 := by
    rw [cutoffPlane, abs_mul]
    exact mul_le_one₀ (h _) (abs_nonneg _) (h _)
  exact (mul_le_of_le_one_right (abs_nonneg _) (hχ _)).trans (abs_scaled_triangle_le _ _ _ hr)

theorem regularized_triple_matches (hX : Measurable X) (hu : UnitIntensity P X)
    (hs : Stationary P X) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (h₃ : LocalMoment P X 3)
    (hm : Matches P X 3) {r ε : ℝ} (hr : 1/2 ≤ r) (he : 0 < ε) (hmargin : 2*r+5*ε < 2) :
    2 * (∑' u : ℤ × ℤ, cutoffTriple r ε cutoffPlane (GridX u.1,GridX u.2) *
      ∫ N, (anchoredTripleCount N u.1 u.2:ℝ) ∂occupationLaw P X) =
      ∫ z : ℝ × ℝ, cutoffTriple r ε cutoffPlane z * referenceThree z := by
  let w := narrowAnchor ε he
  let g := dilateSchwartz bandCutoff ε he
  let F := regularizedTriple r (anchoredTriple w g)
  let G := cutoffTriple r ε cutoffPlane
  have hG (z : ℝ × ℝ) : (G z : ℂ) = (realTriple r z : ℂ) * (g z.1 * g z.2) := by
    simp only [G,cutoffTriple,cutoffPlane,g,dilateSchwartz_apply,Complex.ofReal_mul]
    rw [Complex.conj_eq_iff_re.mp (bandCutoff_real _),Complex.conj_eq_iff_re.mp (bandCutoff_real _)]
  have hF (x : Coordinates 3) : F x = w (x 0) * (G (x 1-x 0,x 2-x 0) : ℂ) := by
    simp only [F,regularizedTriple_apply,absoluteTriple,anchoredTriple_apply,hG]
    ring
  have hw := narrowAnchor_support ε he
  have hg := dilateSchwartz_support _ _ he bandCutoff_support
  have admiss : StrictTest F := strict_regularizedTriple (by linarith : 0 ≤ r)
    (by linarith : 2*r+(ε+4*ε)<2) _ (bandwidth_anchoredTriple w g hw hg)
  have ha := anchored_triple_expectation hX hu hs hl h₃ w (fun z => (G z : ℂ)) F hF
    (hw.trans (Icc_subset_Ioo (by linarith) (by linarith))) (narrowAnchor_integral ε he)
    (summable_cutoffTriple_samples hr ε)
  have eq := ha.symm.trans ((hm F admiss).trans (ref_regularized_anchoredTriple w g r))
  rw [show (∫ t, w t) = 1 from narrowAnchor_integral ε he, one_mul] at eq
  simp_rw [← hG] at eq
  apply Complex.ofReal_injective
  rw [← tsum_mul_left, Complex.ofReal_tsum, ← integral_complex_ofReal]
  refine Eq.trans (tsum_congr fun u => ?_) (Eq.trans eq ?_)
  · push_cast
    ring
  · exact integral_congr_ae (ae_of_all _ fun z => (Complex.ofReal_mul _ _).symm)

#print axioms summable_cutoffTriple_samples
#print axioms regularized_triple_matches
end Work2.Model
