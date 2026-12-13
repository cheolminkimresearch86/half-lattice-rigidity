module

public import Work2.W8AbsoluteCells
public import Work2.W8QuantVariance
public import Work2.PairMoment

@[expose] public section

/-! Seven-diagram occurrence expansion and transfer of the centered weighted statistic. -/
noncomputable section
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal
namespace Work2.W8
open Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

def labelTest {n : ℕ} (C : Config) (F : Coordinates n → ℝ) :=
  ∑' l : Fin n ↪ C.Label, F (fun i => (l i).1)

def sampleWeightedPair (C : Config) (v f : ℝ → ℝ) (L : ℝ) :=
  labelTest C (fun x : Coordinates 2 => weightedEdge v f L (x 0) (x 1))/L

theorem sample_integral_eq_test {n : ℕ} (C : Config) (F : Coordinates n → ℝ) (hF : Integrable F (absoluteSample n C)) :
    (∫ x, F x ∂absoluteSample n C) = labelTest C F := by
  rw [absoluteSample] at hF ⊢
  rw [integral_sum_measure hF]
  simp only [integral_dirac,labelTest]

theorem labelTest_L1 {n : ℕ} (hX : Measurable X) {F : Coordinates n → ℝ}
    (hF : Integrable F (absoluteLaw P X n)) : Integrable (fun ω => labelTest (X ω) F) P ∧
      (∫ ω, labelTest (X ω) F ∂P) = ∫ x, F x ∂absoluteLaw P X n := by
  let K : Kernel Ω (Coordinates n) := ⟨absoluteSample n ∘ X,(absoluteSample_measurable n).comp hX⟩
  change Integrable F (K ∘ₘ P) at hF
  have he : (fun ω => ∫ x, F x ∂K ω) =ᵐ[P] fun ω => labelTest (X ω) F := by
    filter_upwards [Measure.ae_integrable_of_integrable_comp hF] with ω hw
    exact sample_integral_eq_test _ F hw
  have hw := hF
  rw [Measure.comp_eq_comp_const_apply] at hw
  exact ⟨hw.integral_comp.congr he,(integral_congr_ae he.symm).trans (integral_randomMeasure K.measurable hF).symm⟩

theorem ae_summable_labels {n : ℕ} (hX : Measurable X) {F : Coordinates n → ℝ}
    (hF : Integrable F (absoluteLaw P X n)) :
    ∀ᵐ ω ∂P, Summable (fun l : Fin n ↪ (X ω).Label => F (fun i => (l i).1)) := by
  filter_upwards [ae_integrable_randomMeasure ((absoluteSample_measurable n).comp hX) hF] with ω hw
  have h := hw.hasFiniteIntegral
  change (∫⁻ x, ‖F x‖ₑ ∂absoluteSample n (X ω)) < ∞ at h
  rw [absoluteSample,lintegral_sum_measure] at h
  simp only [lintegral_dirac] at h
  exact Summable.of_norm (by simpa only [toReal_enorm] using! (ENNReal.hasSum_toReal h.ne).summable)

set_option maxHeartbeats 1000000 in
theorem weighted_square_identity (C : Config) (v f : ℝ → ℝ) (L : ℝ)
    (hs : Summable (fun l : Fin 2 ↪ C.Label => weightedEdge v f L (l 0).1 (l 1).1)) :
    sampleWeightedPair C v f L ^ 2 = (∑ d : PairDiagram, labelTest C (weightedDiagram d v f L))/L^2 := by
  let H (l : Fin 2 ↪ C.Label) := weightedEdge v f L (l 0).1 (l 1).1
  let E := ((diagramEmbeddingEquiv C.Label).symm.trans (pairOfEdgesEquiv C.Label).symm).trans (edgesAsEmbeddings C.Label)
  let U (e : (Fin 2 ↪ C.Label) × (Fin 2 ↪ C.Label)) := H e.1 * H e.2
  have hu : Summable U := summable_mul_of_summable_norm hs.norm hs.norm
  have he : Summable (fun y => U (E y)) := E.summable_iff.mpr hu
  have hp (d : PairDiagram) (l : Fin d.arity ↪ C.Label) : U (E ⟨d,l⟩) = weightedDiagram d v f L (fun i => (l i).1) := by cases d <;> rfl
  rw [sampleWeightedPair,div_pow]
  congr 1
  change (∑' l, H l)^2 = _
  rw [sq,tsum_mul_tsum_of_summable_norm hs.norm hs.norm,←E.tsum_eq U,he.tsum_sigma]
  simp_rw [hp]
  rw [tsum_fintype]
  rfl

theorem weighted_mean_square [IsProbabilityMeasure P] (hX : Measurable X) (v f : ℝ → ℝ) (L m : ℝ)
    (hF : Integrable (fun x : Coordinates 2 => weightedEdge v f L (x 0) (x 1)) (absoluteLaw P X 2))
    (hD : ∀ d : PairDiagram, Integrable (weightedDiagram d v f L) (absoluteLaw P X d.arity)) :
    (∫ ω, (sampleWeightedPair (X ω) v f L - m)^2 ∂P) =
      (∑ d : PairDiagram, ∫ x, weightedDiagram d v f L x ∂absoluteLaw P X d.arity)/L^2 -
        2*m*((∫ x : Coordinates 2, weightedEdge v f L (x 0) (x 1) ∂absoluteLaw P X 2)/L)+m^2 := by
  let q := fun ω => sampleWeightedPair (X ω) v f L
  have hq : Integrable q P := (labelTest_L1 hX hF).1.div_const _
  have hi (d : PairDiagram) := (labelTest_L1 hX (hD d)).1
  have he : (fun ω => (q ω)^2) =ᵐ[P] fun ω =>
      (∑ d : PairDiagram, labelTest (X ω) (weightedDiagram d v f L))/L^2 :=
    (ae_summable_labels hX hF).mono (fun ω hh => weighted_square_identity _ _ _ _ hh)
  have hs := integrable_finsetSum Finset.univ (fun d _ => hi d)
  have hqq : Integrable (fun ω => q ω ^ 2) P := (hs.div_const _).congr he.symm
  have hh : (∫ ω, q ω ^ 2 ∂P) =
      (∑ d : PairDiagram, ∫ x, weightedDiagram d v f L x ∂absoluteLaw P X d.arity)/L^2 := by
    rw [integral_congr_ae he,integral_div,integral_finsetSum _ (fun d _ => hi d)]
    simp_rw [(labelTest_L1 hX (hD _)).2]
  have hf : (∫ ω, q ω ∂P) = (∫ x : Coordinates 2, weightedEdge v f L (x 0) (x 1) ∂absoluteLaw P X 2)/L := by
    simp only [q,sampleWeightedPair,integral_div,(labelTest_L1 hX hF).2]
  change (∫ ω, (q ω - m)^2 ∂P) = _
  simp_rw [show ∀ a:ℝ, (a-m)^2=a^2-2*m*a+m^2 by intro;ring]
  have hpre : Integrable (fun ω => q ω ^ 2 - 2*m*q ω) P := hqq.sub (hq.const_mul _)
  rw [integral_add hpre (integrable_const _),integral_sub hqq (hq.const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul,hh,hf]

#print axioms weighted_square_identity
#print axioms weighted_mean_square
end Work2.W8
