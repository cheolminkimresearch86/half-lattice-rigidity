module

public import Work2.W8PhysicalCutoff
public import Work2.W8QuantPhysical

@[expose] public section

/-! One taper chosen independently of the process transfers any windowed real test
from a finite tolerance on its Schwartz cutoff to a tolerance on the original statistic. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Work2.W8
open Model

theorem coordinateTaper_measurable {n : ℕ} (a : ℝ) : Measurable (@coordinateTaper n a) := by
  have hc : Continuous Cutoffs.chi := by
    have H := Complex.continuous_re.comp Cutoffs.chiTest.continuous
    simpa only [Function.comp_def,Cutoffs.chiTest_apply,Complex.ofReal_re] using! H
  exact Finset.measurable_prod _ (fun i _ => hc.measurable.comp (measurable_const.mul (measurable_pi_apply i)))

theorem integrable_cube_envelope {n : ℕ} {μ : Measure (Coordinates n)} {B : ℝ} {g : Coordinates n → ℝ}
    (hμ : ∀ j, μ (unitCube j) ≤ ENNReal.ofReal B) (hg : Measurable g)
    {D : (Fin n → ℤ) → ℝ} (hD : Summable D) (hD₀ : ∀ j, 0≤D j)
    (hb : ∀ j x, x∈unitCube j → |g x| ≤ D j) : Integrable g μ := by
  refine ⟨hg.aestronglyMeasurable,(cube_envelope_bound hμ (fun j x hx =>
    by simpa only [←ofReal_norm_eq_enorm,Real.norm_eq_abs] using! ENNReal.ofReal_le_ofReal (hb j x hx))).trans_lt ?_⟩
  rw [←ENNReal.ofReal_tsum_of_nonneg hD₀ hD]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- This error is the real part of the ordinary complex factorial-test discrepancy for real tests. -/
def taperedDiscrepancy {n : ℕ} (μ : Measure (Coordinates n)) (g : Coordinates n → ℝ) (a : ℝ) :=
  |(∫ x, g x*coordinateTaper a x ∂μ) - ∫ x, (g x*coordinateTaper a x)*sineDensity x|

theorem eventually_taper_transfer {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0<n) (h₄ : n≤4)
    {g : Coordinates n → ℝ} (hg : Measurable g) {L C ε : ℝ} (hL : 0<L) (hC : 0≤C) (he : 0<ε)
    (hb : ∀ x, |g x|≤C*∏ i,QuantWindows.v (x i/L)) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Config),
      Measurable X → UnitCellL4 P X → taperedDiscrepancy (absoluteLaw P X n) g a ≤ ε/3 →
      |(∫ x, g x ∂absoluteLaw P X n) - ∫ x, g x*sineDensity x| ≤ ε := by
  obtain ⟨W,hW,hW₀,hw⟩ := scaled_window_envelope hL
  let D (j : Fin n → ℤ) := C*∏ i,W (j i)
  have hD : Summable D := (product_envelope_summable hW hW₀).mul_left C
  have hD₀ (j) : 0≤D j := mul_nonneg hC (Finset.prod_nonneg fun _ _ => hW₀ _)
  have hB (j x) (hx : x∈unitCube j) : |g x| ≤ D j := by
    refine (hb x).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun i _ => QuantWindows.v_nonneg _) ?_) hC)
    exact fun i _ => (le_abs_self _).trans (hw _ _ (hx i))
  let r (x : Coordinates n) := g x*sineDensity x
  have hr : Measurable r := hg.mul (sineGram_det_measurable (fun i => measurable_pi_apply i))
  have hR (j x) (hx : x∈unitCube j) : |r x| ≤ D j := by
    rw [show r x = _ from rfl,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sineDensity_le_one _)).trans (hB j x hx)
  let B : ℝ := 5^n
  have hV (j : Fin n → ℤ) : volume (unitCube j) ≤ ENNReal.ofReal B := by
    rw [unitCube_volume]
    exact (by norm_num : (1:ℝ≥0∞) = ENNReal.ofReal 1) ▸ ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num : (1:ℝ)≤5))
  have hsmall := uniform_taper_cell_error hD hD₀ (B:=B) (by dsimp [B];positivity) (show 0<ε/3 by positivity)
  filter_upwards [hsmall] with a ha
  intro P _ X hX hc ht
  let μ := absoluteLaw P X n
  have hμ (j : Fin n → ℤ) : μ (unitCube j) ≤ ENNReal.ofReal B := by
    simpa [B,ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤5)] using! absolute_cube_mass hn h₄ hX hc j
  have hdiff (ν : Measure (Coordinates n)) (q : Coordinates n → ℝ) (hq : Measurable q)
      (hm : ∀ j, ν (unitCube j) ≤ ENNReal.ofReal B) (hd : ∀ j x, x∈unitCube j → |q x|≤D j) :
      |(∫ x, q x ∂ν) - ∫ x, q x*coordinateTaper a x ∂ν| < ε/3 := by
    have hi := integrable_cube_envelope hm hq hD hD₀ hd
    have hi' := integrable_cube_envelope (g := fun x => q x * coordinateTaper a x) hm (hq.mul (coordinateTaper_measurable a)) hD hD₀ (fun j x hx => by
      rw [abs_mul,abs_of_nonneg (coordinateTaper_unit a x).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (coordinateTaper_unit a x).2).trans (hd j x hx))
    rw [←integral_sub hi hi']
    simp_rw [←mul_one_sub]
    exact ha ν q hm hd
  have Hu := hdiff μ g hg hμ hB
  have Hv := hdiff volume r hr hV hR
  have H : (∫ x, r x*coordinateTaper a x) = ∫ x, (g x*coordinateTaper a x)*sineDensity x := by
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by dsimp [r];ring)
  unfold taperedDiscrepancy at ht
  rw [←H] at ht
  exact abs_le.mpr ⟨by linarith [(abs_lt.mp Hu).1,(abs_lt.mp Hv).2,(abs_le.mp ht).1],
    by linarith [(abs_lt.mp Hu).2,(abs_lt.mp Hv).1,(abs_le.mp ht).2]⟩

#print axioms eventually_taper_transfer
end Work2.W8
