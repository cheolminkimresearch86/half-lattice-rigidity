module

public import Work2.PairMoment
public import Work2.FactorialExpectation
public import Work2.PairTest
public import Work2.Dilate

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! The exact second-moment transfer for the anchored pair statistic of
Lemma 2, from the original restricted correlations and local moments. -/
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform
namespace Work2

def pairTestAt (w f : SchwartzMap ℝ ℂ) (L : ℝ) (hL : 0 < L) :
    SchwartzMap (Model.Coordinates 2) ℂ :=
  Model.anchoredPair (dilateSchwartz w L⁻¹ (inv_pos.mpr hL)) f

@[simp] theorem pairTestAt_apply (w f : SchwartzMap ℝ ℂ) (L : ℝ) (hL : 0 < L)
    (x : Model.Coordinates 2) :
    pairTestAt w f L hL x = w (x 0/L) * f (x 1-x 0) := by
  simp [pairTestAt, div_eq_inv_mul]

def diagramWeight (d : PairDiagram) (L : ℝ) (w f : ℝ → ℂ)
    (x : Model.Coordinates d.arity) : ℂ :=
  let y := fun i => x (d.slots i)
  w (y 0/L) * f (y 1-y 0) * w (y 2/L) * f (y 3-y 2)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Model.Config}

/-- The four-, three-, and two-label reference integrals from Matches are
the true second moment. The pair statistic belongs to L². -/
theorem pair_second_moment_of_integrable (hX : Measurable X) (hu : Model.UnitIntensity P X)
    (hiF : ∀ (r : ℕ), 0 < r → r ≤ 4 → ∀ F : SchwartzMap (Model.Coordinates r) ℂ,
      Integrable (fun ω => (X ω).factorialSum F) P)
    (h2 : Model.Matches P X 2) (h3 : Model.Matches P X 3) (h4 : Model.Matches P X 4)
    (w f : SchwartzMap ℝ ℂ) (L b B : ℝ) (hL : 0<L)
    (hw : tsupport (𝓕 (w : ℝ → ℂ)) ⊆ Icc (-B) B) (hf : tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Icc (-b) b)
    (hb : 4*b+2*B/L < 2) :
    MemLp (fun ω => (X ω).factorialSum (pairTestAt w f L hL)) 2 P ∧
    (∫ ω, ((X ω).factorialSum (pairTestAt w f L hL))^2 ∂P) =
      ∑ d : PairDiagram, ∫ x : Model.Coordinates d.arity,
        diagramWeight d L w f x * (Model.sineDensity x : ℂ) := by
  let T := pairTestAt w f L hL
  obtain ⟨Q,hQ,hval⟩ := strict_square_test w f L b B hL hw hf hb
  have prod (x : Model.Coordinates 4) : Q x = T ![x 0,x 1] * T ![x 2,x 3] := by
    simp [T, hval, mul_assoc]
  have hi (d : PairDiagram) : Integrable (fun ω => (X ω).factorialSum (restrictLabels d.slots d.onto Q)) P :=
    hiF d.arity (by cases d <;> decide) (by cases d <;> decide) _
  constructor
  · apply (memLp_two_iff_integrable_sq_norm (hiF 2 (by decide) (by decide) T).aestronglyMeasurable).2
    have hsum : Integrable (fun ω => ∑ d : PairDiagram, (X ω).factorialSum (restrictLabels d.slots d.onto Q)) P :=
      integrable_finsetSum _ fun d _ => hi d
    have hsq : Integrable (fun ω => ((X ω).factorialSum T)^2) P := hsum.congr
      ((ae_factorial_pair_square hX hu T Q prod).mono fun _ h => h.symm)
    simpa only [norm_pow] using hsq.norm
  · rw [factorial_square_transfer hX hu T Q prod hQ hi h2 h3 h4]
    apply Finset.sum_congr rfl
    intro d _
    apply integral_congr_ae
    filter_upwards with x
    rw [restrictLabels_apply, hval]
    rfl

theorem pair_second_moment (hX : Measurable X) (hs : Model.Stationary P X)
    (hu : Model.UnitIntensity P X) (hm : Model.LocalMoment P X 4)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported)
    (h2 : Model.Matches P X 2) (h3 : Model.Matches P X 3) (h4 : Model.Matches P X 4)
    (w f : SchwartzMap ℝ ℂ) (L b B : ℝ) (hL : 0<L)
    (hw : tsupport (𝓕 (w : ℝ → ℂ)) ⊆ Icc (-B) B) (hf : tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Icc (-b) b)
    (hb : 4*b+2*B/L < 2) :
    MemLp (fun ω => (X ω).factorialSum (pairTestAt w f L hL)) 2 P ∧
    (∫ ω, ((X ω).factorialSum (pairTestAt w f L hL))^2 ∂P) =
      ∑ d : PairDiagram, ∫ x : Model.Coordinates d.arity,
        diagramWeight d L w f x * (Model.sineDensity x : ℂ) :=
  pair_second_moment_of_integrable hX hu (fun _ hn h₄ F =>
    Model.integrable_factorial hX hs hu hl hn (hm.lower hX h₄) F) h2 h3 h4 w f L b B hL hw hf hb

#print axioms Work2.pair_second_moment_of_integrable
#print axioms Work2.pairTestAt_apply
#print axioms Work2.pair_second_moment
end Work2
