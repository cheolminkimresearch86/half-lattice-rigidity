module

public import Work2.W8Positive
public import Work2.Formulation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section

/-! Decomposition of the raw pair pairing and the two-cutoff squeeze. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace Work2.W8
open Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {X : Ω → Config} {E : Set Ω}

theorem mass_smul_cond (hE : MeasurableSet E) : P E • cond P E = P.restrict E := by
  by_cases hp : P E = 0
  · simp [hp, Measure.restrict_eq_zero.mpr hp]
  · rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hp (measure_ne_top _ _), one_smul]

theorem rawPair_mixture (hX : Measurable X) (hE : MeasurableSet E) :
    reducedPairMeasure P X = (P E) • reducedPairMeasure (cond P E) X +
      (P Eᶜ) • reducedPairMeasure (cond P Eᶜ) X := by
  let K : Kernel Ω ℝ := ⟨fun ω => (X ω).rawPairMeasure, Config.measurable_rawPairMeasure.comp hX⟩
  change K ∘ₘ P = (P E) • (K ∘ₘ cond P E) + (P Eᶜ) • (K ∘ₘ cond P Eᶜ)
  rw [←Measure.comp_smul, ←Measure.comp_smul, ←Measure.comp_add, mass_smul_cond hE,
    mass_smul_cond hE.compl, Measure.restrict_add_restrict_compl hE]

theorem pairing_mixture (hX : Measurable X) (hE : MeasurableSet E) (b : ℝ → ℝ)
    (hi : Integrable (inverseWeight b) (reducedPairMeasure P X)) :
    pairing (reducedPairMeasure P X) b = P.real E * pairing (reducedPairMeasure (cond P E) X) b +
      P.real Eᶜ * pairing (reducedPairMeasure (cond P Eᶜ) X) b := by
  rw [rawPair_mixture hX hE] at hi ⊢
  unfold pairing
  rw [integral_add_measure hi.left_of_add_measure hi.right_of_add_measure,
    integral_smul_measure, integral_smul_measure, Complex.add_re]
  simp [Complex.real_smul, measureReal_def]

theorem weighted_pairing_bounds (hX : Measurable X) (hE : MeasurableSet E) (b : ℝ → ℝ)
    (hi : Integrable (inverseWeight b) (reducedPairMeasure P X))
    (hpos : 0 ≤ pairing (reducedPairMeasure (cond P E) X) b)
    (hcomp : P Eᶜ ≠ 0 → 0 ≤ pairing (reducedPairMeasure (cond P Eᶜ) X) b) :
    0 ≤ P.real E * pairing (reducedPairMeasure (cond P E) X) b ∧
      P.real E * pairing (reducedPairMeasure (cond P E) X) b ≤ pairing (reducedPairMeasure P X) b := by
  constructor
  · exact mul_nonneg measureReal_nonneg hpos
  · rw [pairing_mixture hX hE b hi]
    apply le_add_of_nonneg_right
    by_cases hp : P Eᶜ = 0
    · simp [measureReal_def,hp]
    · exact mul_nonneg measureReal_nonneg (hcomp hp)

theorem cutoff_sandwich {p γ a v : ℝ} (hp : 0 < p)
    (hl : 0 ≤ p*(a-v+4*γ)) (hu : p*(a-v+4*γ) ≤ 4*γ) :
    -4*γ ≤ a-v ∧ a-v ≤ 4*γ/p-4*γ := by
  have h₁ := nonneg_of_mul_nonneg_right hl hp
  have h₂ := (le_div_iff₀ hp).2 ((mul_comm _ _).trans_le hu)
  constructor <;> linarith

theorem quarter_from_sandwich {p a : ℝ} (hp : 0 < p)
    (h : ∀ γ : ℝ, 0 < γ → γ < 1/8 → ∃ v : ℝ, |v-1/4| ≤ 4*γ ∧
      0 ≤ p*(a-v+4*γ) ∧ p*(a-v+4*γ) ≤ 4*γ) : a = 1/4 := by
  have H : ∀ᶠ γ : ℝ in 𝓝[>] 0, 1/4-8*γ ≤ a ∧ a ≤ 1/4+4*γ/p := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1/8))] with γ hγ hγ'
    obtain ⟨v,hv,hl,hu⟩ := h γ hγ hγ'
    have hsum := cutoff_sandwich hp hl hu
    rw [abs_le] at hv
    constructor <;> linarith [hsum.1,hsum.2]
  have hγ : Tendsto (fun γ : ℝ => γ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply le_antisymm
  · apply ge_of_tendsto (b := a) (by simpa using (tendsto_const_nhds (x:=(1/4:ℝ))).add ((hγ.const_mul 4).div_const p))
    exact H.mono (fun _ h => by simpa only [one_div] using h.2)
  · apply le_of_tendsto (b := a) (by simpa using (tendsto_const_nhds (x:=(1/4:ℝ))).sub (hγ.const_mul 8))
    exact H.mono (fun _ h => by simpa only [one_div] using h.1)

#print axioms rawPair_mixture
#print axioms pairing_mixture
#print axioms weighted_pairing_bounds
#print axioms quarter_from_sandwich
end Work2.W8
