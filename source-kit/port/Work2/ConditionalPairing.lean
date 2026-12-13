module

public import Work2.ConditionalGram
public import Work2.CutoffEnergy

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Finite Gram control passes to absolutely summable tests and to their
conditional pairings. A sequence with zero total coefficient and vanishing
square sum is asymptotically invisible to every square-integrable anchor. -/
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology
namespace Work2.Windows

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℤ → Ω → ℝ} {d : ℝ} {E : Set Ω} {u : Ω → ℝ}

private theorem pair_finite_bound (hE : μ E ≠ 0) (hu : MemLp u 2 (cond μ E))
    (h₂ : ∀ i, MemLp (Y i) 2 μ)
    (hcov : ∀ i j, (∫ x, Y i x * Y j x ∂μ) = (if i=j then (1/4:ℝ) else 0)+d)
    (S : Finset ℤ) (a : ℤ → ℝ) :
    (∑ i ∈ S, a i*(∫ x, Y i x*u x ∂cond μ E))^2 ≤
      ((μ E)⁻¹.toReal*(∫ x, (u x)^2 ∂cond μ E)) *
        ((∑ i ∈ S, (a i)^2)/4 + d*(∑ i ∈ S, a i)^2) := by
  let W (x : Ω) := ∑ i ∈ S, a i*Y i x
  have hw : MemLp W 2 μ := memLp_finsetSum S (fun i _ => (h₂ i).const_mul _)
  have hwν := cond_memLp_of_memLp hE hw
  have hex : (∫ x, W x * u x ∂cond μ E) = ∑ i ∈ S, a i*(∫ x, Y i x*u x ∂cond μ E) := by
    have hi (i : ℤ) : Integrable (fun x => a i*(Y i x*u x)) (cond μ E) :=
      ((cond_memLp_of_memLp hE (h₂ i)).integrable_mul hu).const_mul _
    simp_rw [W,Finset.sum_mul,mul_assoc,integral_finsetSum S (fun i _ => hi i),integral_const_mul]
  have hCS := integral_pairing_square_le hwν hu
  rw [hex] at hCS
  have hcomp : (∫ x, (W x)^2 ∂cond μ E) ≤ (μ E)⁻¹.toReal * ∫ x, (W x)^2 ∂μ := by
    rw [ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun _ => sq_nonneg _) hw.integrable_sq) ENNReal.toReal_nonneg
  have h := hCS.trans (mul_le_mul_of_nonneg_right hcomp (integral_nonneg fun _ => sq_nonneg _))
  simpa only [W,weighted_gram Y h₂ d hcov S a,mul_right_comm] using h

private theorem summable_square_of_abs {a : ℤ → ℝ} (ha : Summable a) :
    Summable (fun k => (a k)^2) := by
  let C := ∑' j, ‖a j‖
  apply Summable.of_norm_bounded (ha.norm.mul_left C)
  intro k
  rw [norm_pow,sq]
  exact mul_le_mul_of_nonneg_right (ha.norm.le_tsum k (fun _ _ => norm_nonneg _)) (norm_nonneg _)

theorem conditional_weighted_bound (hE : μ E ≠ 0) (hu : MemLp u 2 (cond μ E))
    (h₂ : ∀ i, MemLp (Y i) 2 μ)
    (hcov : ∀ i j, (∫ x, Y i x * Y j x ∂μ) = (if i=j then (1/4:ℝ) else 0)+d)
    (a : ℤ → ℝ) (ha : Summable a) :
    Summable (fun k => a k*(∫ x, Y k x*u x ∂cond μ E)) ∧
      (∑' k, a k*(∫ x, Y k x*u x ∂cond μ E))^2 ≤
      ((μ E)⁻¹.toReal*(∫ x, (u x)^2 ∂cond μ E)) *
        ((∑' k, (a k)^2)/4 + d*(∑' k, a k)^2) := by
  let b (k : ℤ) := ∫ x, Y k x*u x ∂cond μ E
  let C := (μ E)⁻¹.toReal*(∫ x, (u x)^2 ∂cond μ E)
  have hb (k : ℤ) : ‖b k‖ ≤ C*(1/4+d)+1 := by
    have h := pair_finite_bound hE hu h₂ hcov {k} (fun _ => 1)
    change ‖b k‖ ≤ _
    have h' : (b k)^2 ≤ C*(1/4+d) := by simpa [b,C] using h
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|b k|-1),sq_abs (b k)]
  have hab : Summable (fun k => a k*b k) := by
    apply Summable.of_norm_bounded (ha.norm.mul_right (C*(1/4+d)+1))
    intro k
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb k) (norm_nonneg _)
  refine ⟨hab,?_⟩
  have hL : Tendsto (fun S : Finset ℤ => ∑ i ∈ S, (a i)^2) atTop (𝓝 (∑' k, (a k)^2)) := (summable_square_of_abs ha).hasSum
  apply le_of_tendsto_of_tendsto (hab.hasSum.pow 2)
    (((Filter.Tendsto.div_const hL 4).add ((ha.hasSum.pow 2).const_mul d)).const_mul C)
  exact Eventually.of_forall fun S => pair_finite_bound hE hu h₂ hcov S a

theorem conditional_sample_pair_limit (hE : μ E ≠ 0) (hu : MemLp u 2 (cond μ E))
    (h₂ : ∀ i, MemLp (Y i) 2 μ)
    (hcov : ∀ i j, (∫ x, Y i x * Y j x ∂μ) = (if i=j then (1/4:ℝ) else 0)+d) :
    Tendsto (fun n => ∑' k, sample n k*(∫ x, Y k x*u x ∂cond μ E)) atTop
      (𝓝 (∫ x, Y 0 x*u x ∂cond μ E)) := by
  let b (k : ℤ) := ∫ x, Y k x*u x ∂cond μ E
  let r (n : ℕ) := ∑' k, (sample n k-delta k)*b k
  let C := (μ E)⁻¹.toReal*(∫ x, (u x)^2 ∂cond μ E)
  have hsq (n : ℕ) : (r n)^2 ≤ C*((∑' k, (sample n k-delta k)^2)/4) := by
    have h := (conditional_weighted_bound hE hu h₂ hcov _ ((summable_sample n).sub summable_delta)).2
    simpa [r,b,C,cutoff_residual_total] using h
  have hc := (cutoff_residual_energy_limit.div_const 4).const_mul C
  simp only [zero_div,mul_zero] at hc
  have hsq0 := squeeze_zero (fun n => sq_nonneg (r n)) hsq hc
  have hr : Tendsto r atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa [Function.comp_def,Real.sqrt_sq_eq_abs] using Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
  have hh (n : ℕ) : (∑' k, sample n k*b k) = r n + b 0 := by
    have hδ := (conditional_weighted_bound hE hu h₂ hcov _ summable_delta).1
    have hs := (conditional_weighted_bound hE hu h₂ hcov _ (summable_sample n)).1
    change Summable (fun k => delta k*b k) at hδ
    change Summable (fun k => sample n k*b k) at hs
    simp only [r, sub_mul, hs.tsum_sub hδ]
    have hD : (∑' k, delta k*b k) = b 0 := by
      rw [tsum_eq_single 0]
      · simp [delta]
      · intro k hk; simp [delta,hk]
    rw [hD]; ring
  change Tendsto (fun n => ∑' k, sample n k*b k) atTop (𝓝 (b 0))
  simp_rw [hh]
  simpa only [zero_add] using hr.add_const (b 0)

#print axioms conditional_weighted_bound
#print axioms conditional_sample_pair_limit
end Work2.Windows
