module

public import Work2.W8QuantPhysical
public import Work2.W8WindowMoments

@[expose] public section

/-! Integrability and linearity of the weighted pair statistics in the alignment inequality. -/
noncomputable section
open MeasureTheory
namespace Work2.W8
open Model Quantitative
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Config}

theorem weightedPair_moments {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, |f x|≤1)
    (hX : Measurable X) (hc : UnitCellL4 P X) {L : ℝ} (hL : 0<L) (m : ℝ) :
    Integrable (fun ω => weightedPair (X ω) L f) P ∧
    Integrable (fun ω => (weightedPair (X ω) L f-m)^2) P := by
  obtain ⟨hF,hD⟩ := weighted_L1 hf hb hX hc hL
  let q := fun ω => weightedPair (X ω) L f
  have hq : Integrable q P := (labelTest_L1 hX hF).1.div_const _
  have hi (d : PairDiagram) := (labelTest_L1 hX (hD d)).1
  have he : (fun ω => (q ω)^2) =ᵐ[P] fun ω =>
      (∑ d : PairDiagram, labelTest (X ω) (weightedDiagram d QuantWindows.v f L))/L^2 :=
    (ae_summable_labels hX hF).mono (fun ω hh => weighted_square_identity _ _ _ _ hh)
  have hs := integrable_finsetSum Finset.univ (fun d _ => hi d)
  have hqq : Integrable (fun ω => q ω ^ 2) P := (hs.div_const _).congr he.symm
  refine ⟨hq,?_⟩
  change Integrable (fun ω => (q ω-m)^2) P
  simp_rw [show ∀ a:ℝ, (a-m)^2=a^2-2*m*a+m^2 by intro;ring]
  exact (hqq.sub (hq.const_mul _)).add (integrable_const _)

noncomputable def edgeMark (t : ℝ) (ht : 0<t) (x : ℝ) := (Cutoffs.inverse (Cutoffs.edge (Cutoffs.polynomialKernel t ht)) x).re

theorem edgeMark_continuous {t : ℝ} (ht : 0<t) : Continuous (edgeMark t ht) := by
  unfold edgeMark
  rw [Cutoffs.inverse_eq_inverseWeight]
  exact Complex.continuous_re.comp (continuous_inverseWeight (Cutoffs.window_integrable _ _))

theorem edge_mark_le_one {t : ℝ} (ht : 0<t) (hu : t<1/8) (x : ℝ) : |edgeMark t ht x|≤1 := by
  apply ((Complex.abs_re_le_norm _).trans (Cutoffs.edge_inner_envelopes ht hu x).1).trans
  unfold Cutoffs.envelope
  split
  · rfl
  · exact (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans (min_le_left _ _)

theorem weightedPair_sub_ae {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x|≤1) (bg : ∀ x, |g x|≤1) (hX : Measurable X) (hc : UnitCellL4 P X) {L : ℝ} (hL : 0<L) :
    (fun ω => weightedPair (X ω) L (fun x => f x-g x)) =ᵐ[P] fun ω => weightedPair (X ω) L f-weightedPair (X ω) L g := by
  filter_upwards [ae_summable_labels hX (weighted_L1 hf bf hX hc hL).1,
    ae_summable_labels hX (weighted_L1 hg bg hX hc hL).1] with ω hω hω'
  unfold weightedPair
  rw [←sub_div]
  congr 1
  change Summable (fun l : Fin 2 ↪ (X ω).Label => weightedEdge QuantWindows.v f L (l 0).1 (l 1).1) at hω
  change Summable (fun l : Fin 2 ↪ (X ω).Label => weightedEdge QuantWindows.v g L (l 0).1 (l 1).1) at hω'
  rw [←hω.tsum_sub hω']
  simp [weightedEdge,mul_sub]

theorem ordinaryPair_sub_integrable {t L : ℝ} (ht : 0<t) (hu : t≤1/16) (hL : 0<L)
    (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 1) (hc : UnitCellL4 P X) :
    Integrable (fun ω => ordinaryPair (X ω) L (fun x => edgeMark t ht x - Cutoffs.innerPolynomial t ht x)) P := by
  let e := edgeMark t ht
  let i := Cutoffs.innerPolynomial t ht
  have em := (edgeMark_continuous ht).measurable
  have im := (Cutoffs.innerPolynomial_continuous ht).measurable
  have be := edge_mark_le_one ht (by linarith)
  have bi := inner_mark_le_one ht (by linarith)
  have he := (weightedPair_moments em be hX hc hL 0).1
  have hi := (weightedPair_moments im bi hX hc hL 0).1
  have hΔ := (he.sub hi).congr (weightedPair_sub_ae em im be bi hX hc hL).symm
  have hw : Integrable (fun ω => windowCount (X ω) L) P :=
    (linear_statistic_campbell hX hs hm (QuantWindows.w_integrable.comp_div hL.ne')).1.div_const _
  exact hΔ.add (hw.const_mul _)

#print axioms weightedPair_moments
#print axioms weightedPair_sub_ae
#print axioms ordinaryPair_sub_integrable
end Work2.W8
