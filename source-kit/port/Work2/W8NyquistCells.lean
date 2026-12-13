module

public import Mathlib.Algebra.Order.Interval.Set.Group

public import Work2.W8PositiveCells
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! Integrating a scaled rational majorant against a measure with bounded
cell masses. The two estimates allow slack in the printed constants. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Work2.W8

private theorem partition_integral (μ : Measure ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x, f x ∂μ) = ∑' j : ℤ, ∫⁻ x in Ico (j:ℝ) (j+1), f x ∂μ := by
  simpa only [iUnion_Ico_intCast,Measure.restrict_univ] using
    lintegral_iUnion (μ:=μ) (fun _ => measurableSet_Ico) (pairwise_disjoint_Ico_intCast ℝ) f

theorem lintegral_cell_comparison {μ : Measure ℝ} {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {c K : ℝ≥0∞} (hc : ∀ j : ℤ, μ (Ico (j:ℝ) (j+1))≤c)
    (hK : ∀ j : ℤ, ∀ x∈Ico (j:ℝ) (j+1), ∀ y∈Ico (j:ℝ) (j+1), f x ≤ K*f y) :
    (∫⁻ x, f x ∂μ) ≤ c*K*∫⁻ x, f x := by
  simp only [partition_integral μ f,partition_integral volume f,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  let I := Ico (j:ℝ) (j+1)
  have hv : volume I=1 := by simp [I,Real.volume_Ico]
  have hu (x : ℝ) (hx : x∈I) : f x ≤ K*(∫⁻ y in I, f y) := by
    rw [←lintegral_const_mul _ hf]
    calc
      _ = ∫⁻ _ in I, f x := by rw [setLIntegral_const,hv,mul_one]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ico (hK _ _ hx)
  calc
    _ ≤ ∫⁻ _ in I, K*(∫⁻ y in I, f y) ∂μ := setLIntegral_mono' measurableSet_Ico hu
    _ ≤ _ := by rw [setLIntegral_const]; simpa only [mul_assoc,mul_left_comm,mul_comm] using
                  (mul_le_mul_left (hc j) (K*(∫⁻ y in I, f y)))

def rationalMajorant (s x : ℝ) := (1+(x/s)^2)⁻¹

theorem majorant_nonneg (s x : ℝ) : 0≤rationalMajorant s x := by unfold rationalMajorant;positivity

theorem majorant_continuous (s : ℝ) : Continuous (rationalMajorant s) := by
  unfold rationalMajorant
  apply Continuous.inv₀ (by fun_prop)
  intro x;positivity

theorem majorant_integrable {s : ℝ} (hs : 0<s) : Integrable (rationalMajorant s) :=
  integrable_inv_one_add_sq.comp_div hs.ne'

theorem majorant_integral {s : ℝ} (hs : 0<s) : ∫ x, rationalMajorant s x = s*Real.pi := by
  change (∫ x, (fun v:ℝ => (1+v^2)⁻¹) (x/s))=_
  rw [Measure.integral_comp_div (fun v:ℝ => (1+v^2)⁻¹) s,integral_univ_inv_one_add_sq,abs_of_pos hs,smul_eq_mul]

theorem majorant_comparable {s x y : ℝ} (hs : 1≤s) (hxy : |x-y|≤1) :
    rationalMajorant s x ≤ 4*rationalMajorant s y := by
  have hp : 0<s := by linarith
  have h₂ : (x-y)^2 ≤ (1:ℝ)^2 := sq_le_sq.mpr (by simpa only [abs_one] using! hxy)
  have hsq : y^2≤2*x^2+2 := by nlinarith [sq_nonneg (2*x-y)]
  have hden : 1+(y/s)^2 ≤ 4*(1+(x/s)^2) := by
    field_simp [hp.ne']
    nlinarith [sq_nonneg x,show 1≤s^2 by nlinarith [sq_nonneg (s-1)]]
  unfold rationalMajorant
  rw [←one_div,←one_div,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using! hden

theorem majorant_measure {μ : Measure ℝ} {c s : ℝ} (hc : 0≤c) (hs : 1≤s)
    (hμ : ∀ j : ℤ, μ (Ico (j:ℝ) (j+1))≤ENNReal.ofReal c) :
    Integrable (rationalMajorant s) μ ∧ (∫ x,rationalMajorant s x ∂μ)≤4*c*s*Real.pi := by
  let F (x : ℝ) := ENNReal.ofReal (rationalMajorant s x)
  have hp : 0<s := by linarith
  have hfc := (majorant_continuous s).measurable
  have hfin : (∫⁻ x,F x) = ENNReal.ofReal (s*Real.pi) := by
    rw [←majorant_integral hp,ofReal_integral_eq_lintegral_ofReal (majorant_integrable hp) (ae_of_all _ (majorant_nonneg s))]
  have hC := lintegral_cell_comparison (f:=F) hfc.ennreal_ofReal (c:=ENNReal.ofReal c) (K:=4) hμ (by
    intro j x hx y hy
    have ht : |x-y|≤1 := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
    have h := ENNReal.ofReal_le_ofReal (majorant_comparable hs ht)
    simpa [F,ENNReal.ofReal_mul (by norm_num : 0≤(4:ℝ))] using! h)
  rw [hfin] at hC
  have hbound : (∫⁻ x,F x ∂μ) ≤ ENNReal.ofReal (4*c*s*Real.pi) := by
    convert! hC using 1
    rw [show 4*c*s*Real.pi=c*4*(s*Real.pi) by ring,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hc]
    norm_num
  have hi : Integrable (rationalMajorant s) μ := by
    refine ⟨hfc.aestronglyMeasurable,?_⟩
    change (∫⁻ x, ‖rationalMajorant s x‖ₑ ∂μ)<∞
    simp_rw [←ofReal_norm_eq_enorm,Real.norm_of_nonneg (majorant_nonneg _ _)]
    exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (majorant_nonneg s))] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound

#print axioms majorant_measure
end Work2.W8
