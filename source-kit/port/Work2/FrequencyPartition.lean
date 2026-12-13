module

public import Work2.StrictRegion
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-! Finite frequency partition in Appendix B. The phase has the inverse Fourier sign.
All estimates are for arbitrary fixed dimension, including dimension one. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace Work2.Arithmetic
open Model

def phase {n : ℕ} (x ω : Coordinates n) : ℂ :=
  Complex.exp (((2*Real.pi*(∑ i, x i * ω i) : ℝ):ℂ)*Complex.I)

theorem phase_norm {n : ℕ} (x ω : Coordinates n) : ‖phase x ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem continuous_phase {n : ℕ} (x : Coordinates n) : Continuous (phase x) := by
  unfold phase; fun_prop

theorem phase_error {n : ℕ} (x ξ ω : Coordinates n) :
    ‖phase x ω - phase x ξ‖ ≤ (2*Real.pi) * ‖x‖ * bandwidth (ω-ξ) := by
  have h := (lipschitzWith_circleMap 0 1).dist_le_mul (2*Real.pi*(∑ i,x i*ω i)) (2*Real.pi*(∑ i,x i*ξ i))
  simp only [circleMap, Complex.ofReal_one, one_mul, zero_add, Real.coe_nnabs, abs_one,
    dist_eq_norm, Real.norm_eq_abs] at h
  have h' : ‖phase x ω - phase x ξ‖ ≤ |2*Real.pi*(∑ i,x i*ω i) - 2*Real.pi*(∑ i,x i*ξ i)| := by simpa only [phase,one_mul] using h
  apply h'.trans
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0<2*Real.pi)]
  rw [mul_assoc (2*Real.pi) ‖x‖]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    |∑ i, (x i * ω i - x i * ξ i)| ≤ ∑ i, |x i * ω i - x i * ξ i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖x‖ * |ω i-ξ i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using norm_le_pi_norm x i) (abs_nonneg _)
    _ = ‖x‖ * bandwidth (ω-ξ) := by simp [bandwidth,Finset.mul_sum]

theorem tensor_margin {n : ℕ} {ω ξ : Coordinates n} {a h σ : ℝ}
    (hf : bandwidth ξ ≤ 2-σ) (hd : bandwidth (ω-ξ) ≤ h) (ha : h + n*a < σ) :
    (∑ i, (|ω i| + a)) < 2 := by
  have hsum : bandwidth ω ≤ bandwidth (ω-ξ) + bandwidth ξ := by
    unfold bandwidth
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simpa only [Pi.sub_apply, sub_add_cancel] using abs_add_le (ω i-ξ i) (ξ i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  change bandwidth ω + ↑n * a < 2
  linarith

private theorem integrable_phase_mul {n : ℕ} {F : Coordinates n → ℂ} (hF : Integrable F)
    (x : Coordinates n) : Integrable (fun ξ => F ξ * phase x ξ) := by
  refine hF.norm.mono' (hF.aestronglyMeasurable.mul (continuous_phase x).aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall (fun ξ => by simp [norm_mul, phase_norm])

/-- Per-box coefficient is the integral of F over that box. -/
theorem box_error {n : ℕ} {F : Coordinates n → ℂ} {B : Set (Coordinates n)}
    (hF : Integrable F) (hB : MeasurableSet B) (x ω : Coordinates n) {h : ℝ}
    (hd : ∀ ξ ∈ B, bandwidth (ω-ξ) ≤ h) :
    ‖(∫ ξ in B, F ξ) * phase x ω - ∫ ξ in B, F ξ * phase x ξ‖ ≤
      ((2*Real.pi)*‖x‖*h) * ∫ ξ in B, ‖F ξ‖ := by
  rw [← integral_mul_const, ← integral_sub (hF.integrableOn.mul_const _) (integrable_phase_mul hF x).integrableOn,
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hF.norm.integrableOn).const_mul _)
  filter_upwards [ae_restrict_mem hB] with ξ hξ
  rw [← mul_sub, norm_mul, mul_comm _ ‖F ξ‖]
  exact mul_le_mul_of_nonneg_left ((phase_error x ξ ω).trans
    (mul_le_mul_of_nonneg_left (hd ξ hξ) (by positivity))) (norm_nonneg _)

/-- Sum of the individual boxes over a disjoint measurable finite partition. -/
theorem partition_error {n : ℕ} {ι : Type*} [Fintype ι]
    {F : Coordinates n → ℂ} (hF : Integrable F) (B : ι → Set (Coordinates n))
    (hB : ∀ i, MeasurableSet (B i)) (hdj : Pairwise (Function.onFun Disjoint B))
    (ω : ι → Coordinates n) (x : Coordinates n) {h : ℝ}
    (hd : ∀ i ξ, ξ ∈ B i → bandwidth (ω i - ξ) ≤ h) :
    ‖(∑ i, (∫ ξ in B i, F ξ) * phase x (ω i)) -
      ∫ ξ in ⋃ i, B i, F ξ * phase x ξ‖ ≤
      ((2*Real.pi)*‖x‖*h) * ∫ ξ in ⋃ i, B i, ‖F ξ‖ := by
  rw [integral_iUnion hB hdj (integrable_phase_mul hF x).integrableOn,
      integral_iUnion hB hdj hF.norm.integrableOn, tsum_fintype, tsum_fintype,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => box_error hF (hB i) x (ω i) (hd i)))

end Work2.Arithmetic
