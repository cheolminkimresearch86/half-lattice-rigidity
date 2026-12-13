module

public import Work2.PairPatterns
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace Work2.Model

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

def pairMark (j : ℤ) (N : ℤ → ℕ) : ℝ := distinctPairCount N 0 j

theorem measurable_pairMark (j : ℤ) : Measurable (pairMark j) := by
  have h (i : ℤ) : Measurable (fun N : ℤ → ℕ => N i) := measurable_pi_apply i
  apply (measurable_of_countable (fun t : ℕ => (t : ℝ))).comp
  by_cases hj : j = 0
  · simpa [pairMark,distinctPairCount,hj] using! (measurable_of_countable Work2.falling2).comp (h 0)
  · simpa [pairMark,distinctPairCount,hj] using! (h 0).mul (h j)

theorem pairMark_bound (j : ℤ) (N : ℤ → ℕ) :
    pairMark j N ≤ (N 0 : ℝ)^2 + (N j : ℝ)^2 := by
  by_cases hj : j = 0
  · subst j
    have h : Work2.falling2 (N 0) ≤ (N 0)^2 := by
      simpa [Work2.falling2,pow_two] using Nat.mul_le_mul_left (N 0) (Nat.sub_le (N 0) 1)
    simp only [pairMark, distinctPairCount, if_pos rfl]
    exact_mod_cast h.trans (Nat.le_add_right _ _)
  · simp [pairMark,distinctPairCount,hj]
    nlinarith [sq_nonneg ((N 0:ℝ) - N j), sq_nonneg (N 0:ℝ), sq_nonneg (N j:ℝ)]

theorem pairMark_moments (hX : Measurable X) (hs : Stationary P X) (h₂ : LocalMoment P X 2) :
    ∃ B : ℝ, ∀ j : ℤ, Integrable (fun ω => pairMark j (X ω).occupation) P ∧
      (∫ ω, pairMark j (X ω).occupation ∂P) ≤ B := by
  let Q := occupationLaw P X
  have hN : Measurable (fun ω => (X ω).occupation) := Config.measurable_occupation.comp hX
  have hi (i : ℤ) : Integrable (fun N : ℤ → ℕ => (N i : ℝ)^2) Q := occupationLaw_moment hX h₂ i
  have hsm (i : ℤ) : Measurable (fun N : ℤ → ℕ => (N i : ℝ)^2) :=
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_pi_apply i)).pow_const _
  have he (i : ℤ) : (∫ N, (N i : ℝ)^2 ∂Q) = ∫ N, (N 0 : ℝ)^2 ∂Q := by
    have h := occupationLaw_invariant hX hs i
    have e := integral_map (μ := Q) h.measurable.aemeasurable (hsm 0).aestronglyMeasurable
    rw [h.map_eq] at e
    simpa [Work2.Windows.siteShift] using e.symm
  refine ⟨2 * ∫ N, (N 0 : ℝ)^2 ∂Q, ?_⟩
  intro j
  have hb : Integrable (pairMark j) Q :=
    ((hi 0).add (hi j)).mono' (measurable_pairMark j).aestronglyMeasurable (ae_of_all _ fun N => by
      rw [Real.norm_of_nonneg (show 0 ≤ pairMark j N from Nat.cast_nonneg _)]
      exact pairMark_bound _ _)
  constructor
  · exact hb.comp_aemeasurable hN.aemeasurable
  · change (∫ ω, pairMark j (Config.occupation (X ω)) ∂P) ≤ _
    rw [← integral_map hN.aemeasurable (measurable_pairMark j).aestronglyMeasurable]
    change (∫ N, pairMark j N ∂Q) ≤ _
    calc
      _ ≤ ∫ N, (N 0 : ℝ)^2 + (N j : ℝ)^2 ∂Q :=
        integral_mono hb ((hi 0).add (hi j)) (pairMark_bound j)
      _ = _ := by rw [integral_add (hi 0) (hi j), he j]; ring

def shiftEncode (X : Ω → Config) (i : ℤ) (ω : Ω) : ℝ × (ℤ → ℕ) :=
  ((X ω).phase, fun k => (X ω).occupation (k+i))

theorem measurable_shiftEncode (hX : Measurable X) (i : ℤ) : Measurable (shiftEncode X i) :=
  (Config.measurable_phase.comp hX).prodMk (Measurable.of_eval fun k =>
    (measurable_pi_apply (k+i)).comp (Config.measurable_occupation.comp hX))

theorem map_shiftEncode (hX : Measurable X) (hs : Stationary P X) (i : ℤ) :
    P.map (shiftEncode X i) = P.map (fun ω => (X ω).encode) := by
  simpa [shiftEncode] using! joint_stationary hX hs (-i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_shiftEncode (hX : Measurable X) (hs : Stationary P X) (i : ℤ)
    {G : ℝ × (ℤ → ℕ) → E} (hG : StronglyMeasurable G) :
    (∫ ω, G (shiftEncode X i ω) ∂P) = ∫ ω, G (X ω).encode ∂P := by
  have hE : Measurable (fun ω => (X ω).encode) := Config.measurable_encode.comp hX
  rw [← integral_map (measurable_shiftEncode hX i).aemeasurable hG.aestronglyMeasurable,
      map_shiftEncode hX hs, integral_map hE.aemeasurable hG.aestronglyMeasurable]

theorem integrable_shiftEncode_iff (hX : Measurable X) (hs : Stationary P X) (i : ℤ)
    {G : ℝ × (ℤ → ℕ) → E} (hG : StronglyMeasurable G) :
    Integrable (fun ω => G (shiftEncode X i ω)) P ↔ Integrable (fun ω => G (X ω).encode) P := by
  have hE : Measurable (fun ω => (X ω).encode) := Config.measurable_encode.comp hX
  change Integrable (G ∘ shiftEncode X i) P ↔ Integrable (G ∘ (fun ω => (X ω).encode)) P
  rw [← integrable_map_measure hG.aestronglyMeasurable (measurable_shiftEncode hX i).aemeasurable,
      map_shiftEncode hX hs, integrable_map_measure hG.aestronglyMeasurable hE.aemeasurable]

#print axioms pairMark_moments
#print axioms integral_shiftEncode
#print axioms integrable_shiftEncode_iff
end Work2.Model
