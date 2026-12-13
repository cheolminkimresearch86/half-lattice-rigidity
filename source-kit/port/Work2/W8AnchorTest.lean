module

public import Work2.W8AnchorRaw
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace Work2.Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}
variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bochner integration through a measurable random measure with an integrable test. -/
theorem integral_randomMeasure {K : Ω → Measure α} (hK : Measurable K) {g : α → E}
    (hg : Integrable g (P.bind K)) :
    ∫ z, g z ∂(P.bind K) = ∫ ω, ∫ z, g z ∂K ω ∂P := by
  let κ : Kernel Ω α := ⟨K,hK⟩
  change ∫ z, g z ∂(κ ∘ₘ P) = _
  rw [Measure.comp_eq_comp_const_apply]
  apply ProbabilityTheory.Kernel.integral_comp
  exact hg

theorem ae_integrable_randomMeasure {K : Ω → Measure α} (hK : Measurable K) {g : α → E}
    (hg : Integrable g (P.bind K)) : ∀ᵐ ω ∂P, Integrable g (K ω) := by
  let κ : Kernel Ω α := ⟨K,hK⟩
  exact Measure.ae_integrable_of_integrable_comp (κ := κ) hg

theorem integral_rawAnchorLaw [CompleteSpace E] (hX : Measurable X) {g : ℝ × ℝ → E}
    (hg : Integrable g (rawAnchorLaw P X)) :
    ∫ z, g z ∂rawAnchorLaw P X =
      ∫ ω, ∑' l : (X ω).Label × (X ω).Label, g (l.1.1,l.2.1-l.1.1) ∂P := by
  let m := Prod.map (id : ℝ → ℝ) (fun v : Coordinates 1 => v 0)
  have hm : Measurable m := measurable_id.prodMap (measurable_pi_apply 0)
  have hK : Measurable (fun ω => (X ω).sampleAnchor 1 true) := (Config.measurable_sampleAnchor _ _).comp hX
  have hh : Integrable (g ∘ m) (tupleAnchorLaw P X 1 true) := hg.comp_measurable hm
  rw [rawAnchorLaw, integral_map hm.aemeasurable hg.aestronglyMeasurable]
  change ∫ z, (g ∘ m) z ∂P.bind _ = _
  rw [integral_randomMeasure hK hh]
  apply integral_congr_ae
  filter_upwards [ae_integrable_randomMeasure hK hh] with ω hω
  rw [Config.sampleAnchor] at hω ⊢
  simp only [↓reduceIte] at hω ⊢
  rw [integral_sum_measure hω]
  simp only [integral_dirac]
  exact (finTwoArrowEquiv (X ω).Label).tsum_eq (fun l => g (l.1.1,l.2.1-l.1.1))

theorem factorial_integral_anchor (hX : Measurable X) (hst : Stationary P X) (n : ℕ)
    (hm : LocalMoment P X (n+1)) {g : ℝ × Coordinates n → ℂ}
    (hg : Integrable g (volume.prod (factorialReduced P X n))) :
    (∫ ω, (X ω).factorialSum (g ∘ anchorChart) ∂P) =
      ∫ t, ∫ u, g (t,u) ∂factorialReduced P X n := by
  letI := tupleAnchorLaw_finiteOnCompacts hX n false hm
  letI : IsFiniteMeasureOnCompacts (factorialReduced P X n) := finiteOnCompacts_unitSlice _
  have he := factorialAnchorLaw_eq_prod hX hst n hm
  have hK : Measurable (fun ω => (X ω).sampleAnchor n false) := (Config.measurable_sampleAnchor _ _).comp hX
  have hh : Integrable g (factorialAnchorLaw P X n) := he.symm ▸ hg
  rw [← integral_prod _ hg, ← he, factorialAnchorLaw, tupleAnchorLaw, integral_randomMeasure hK hh]
  apply integral_congr_ae
  filter_upwards [ae_integrable_randomMeasure hK hh] with ω hω
  rw [Config.sampleAnchor] at hω ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hω ⊢
  rw [integral_sum_measure hω]
  simp only [integral_dirac, Config.factorialSum, Function.comp_apply]

theorem factorial_pair_anchor (hX : Measurable X) (hst : Stationary P X) (hm : LocalMoment P X 2)
    {w f : ℝ → ℂ} (hw : Integrable w) (hf : Integrable f (factorialPairReduced P X)) :
    (∫ ω, (X ω).factorialSum (fun x : Coordinates 2 => w (x 0) * f (x 1-x 0)) ∂P) =
      (∫ t, w t) * ∫ u, f u ∂factorialPairReduced P X := by
  letI := tupleAnchorLaw_finiteOnCompacts hX 1 false hm
  letI : IsFiniteMeasureOnCompacts (factorialReduced P X 1) := finiteOnCompacts_unitSlice _
  have hfs : Integrable (fun v : Coordinates 1 => f (v 0)) (factorialReduced P X 1) :=
    hf.comp_measurable (measurable_pi_apply 0)
  have H := factorial_integral_anchor hX hst 1 hm (hw.mul_prod hfs)
  change _ = _ at H
  rw [← integral_prod _ (hw.mul_prod hfs), integral_prod_mul w (fun v : Coordinates 1 => f (v 0))] at H
  rw [factorialPairReduced, integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable]
  exact H

#print axioms factorial_integral_anchor
#print axioms factorial_pair_anchor
#print axioms integral_rawAnchorLaw
end Work2.Model
