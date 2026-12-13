module

public import Mathlib.Algebra.Order.Interval.Set.Group

public import Work2.W8RadialCells
public import Work2.W8CellBounds

@[expose] public section

/-! Equation qJ for the actual reduced factorial measure and the polynomial cutoff. -/
open MeasureTheory Set
open scoped ENNReal
namespace Work2.Cutoffs
open Model

theorem envelope_continuous {γ : ℝ} (hp : 0<γ) : Continuous (envelope γ) := by
  have he : envelope γ = fun x => (max 1 |x|)⁻¹ *((max 1 (γ*|x|))^2)⁻¹ := funext (envelope_max hp)
  rw [he]
  apply Continuous.mul
  · apply Continuous.inv₀ (by fun_prop)
    intro x
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  · apply Continuous.inv₀ (by fun_prop)
    intro x
    exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))

theorem envelope_measured_cells {γ : ℝ} (hp : 0<γ) (hu : γ<1) (μ : Measure ℝ)
    (hcell : ∀ j : ℤ, μ (Ico (j:ℝ) (j+1))≤50) :
    Integrable (envelope γ) μ ∧ (∫ x, envelope γ x ∂μ) ≤ 50*(5+2*Real.log (1/γ)) := by
  let W (j : ℤ) := envelope γ (cellRadius j)
  have H := envelope_cell_sum hp hu
  have B (j : ℤ) {x : ℝ} (hx : x∈Ico (j:ℝ) (j+1)) : envelope γ x ≤ W j := by
    have HH := radial_cell_dominates (envelope_antitone hp) j hx
    rcases le_total 0 x with h|h
    · rwa [abs_of_nonneg h] at HH
    · rwa [abs_of_nonpos h,envelope_even] at HH
  have hb : (∫⁻ x, ENNReal.ofReal (envelope γ x) ∂μ) ≤ ENNReal.ofReal ((∑' j, W j)*50) := by
    have hdecomp := lintegral_iUnion (μ:=μ) (fun _ => measurableSet_Ico)
      (pairwise_disjoint_Ico_intCast ℝ) (fun x => ENNReal.ofReal (envelope γ x))
    rw [iUnion_Ico_intCast,Measure.restrict_univ] at hdecomp
    rw [hdecomp,ENNReal.ofReal_mul (tsum_nonneg (fun j => envelope_nonneg _ _)),
      ENNReal.ofReal_tsum_of_nonneg (fun j => envelope_nonneg _ _) H.1,←ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro j
    calc
      _ ≤ ∫⁻ _ in Ico (j:ℝ) (j+1), ENNReal.ofReal (W j) ∂μ := setLIntegral_mono' measurableSet_Ico (fun _ hx => ENNReal.ofReal_le_ofReal (B _ hx))
      _ ≤ _ := by rw [setLIntegral_const]; simpa using! mul_le_mul_right (hcell j) (ENNReal.ofReal (W j))
  have hI : Integrable (envelope γ) μ := by
    refine ⟨(envelope_continuous hp).aestronglyMeasurable,?_⟩
    change (∫⁻ x, ‖envelope γ x‖ₑ ∂μ)<∞
    simpa only [←ofReal_norm_eq_enorm,Real.norm_of_nonneg (envelope_nonneg γ _)] using! hb.trans_lt ENNReal.ofReal_lt_top
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (envelope_nonneg γ))] at hb
  have h' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (tsum_nonneg (fun j => envelope_nonneg _ _)) (by norm_num))).1 hb
  exact ⟨hI,h'.trans (by nlinarith [H.2])⟩

theorem appendix_qJ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Config} (hX : Measurable X) (h4 : W8.UnitCellL4 P X) {γ δ : ℝ} (hp : 0<γ) (hu : γ<1)
    (hδ : δ≤1) :
    (factorialPairReduced P X).real (Ioo (-δ) δ) ≤ 100 ∧
    (∫ x, envelope γ x ∂factorialPairReduced P X) ≤ 50*(5+2*Real.log (1/γ)) := by
  let μ := factorialPairReduced P X
  have hc := W8.factorial_pair_cell_mass hX h4
  have hI : Ioo (-δ) δ ⊆ Ico (-1:ℝ) 0 ∪ Ico 0 1 := by
    intro x hx
    by_cases h : x<0
    · exact Or.inl ⟨by linarith [hx.1],h⟩
    · exact Or.inr ⟨le_of_not_gt h,lt_of_lt_of_le hx.2 hδ⟩
  have hA : μ (Ioo (-δ) δ) ≤ 100 := by
    apply (measure_mono hI).trans
    apply (measure_union_le _ _).trans
    have hh := add_le_add (hc (-1)) (hc 0)
    norm_num at hh ⊢
    exact hh
  constructor
  · exact (ENNReal.toReal_mono (by norm_num : (100:ℝ≥0∞)≠∞) hA).trans_eq (by norm_num)
  · exact (envelope_measured_cells hp hu μ (fun j => hc j)).2

#print axioms appendix_qJ
end Work2.Cutoffs
