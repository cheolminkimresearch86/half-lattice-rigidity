module

public import Work2.PairAveraging

@[expose] public section

/-! Expectation of a band-limited anchored sum with arbitrary countably many
relative patterns. The phase and all occupation-dependent marks may be dependent. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace Work2.Model
variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} {X : Ω → Config}

def marked (w : SchwartzMap ℝ ℂ) (g : ι → ℂ) (m : ι → (ℤ → ℕ) → ℝ)
    (q : ι × ℤ) (z : ℝ × (ℤ → ℕ)) : ℂ :=
  w (z.1+(q.2:ℝ)/2) * g q.1 * (m q.1 z.2 : ℂ)

theorem measurable_marked (w : SchwartzMap ℝ ℂ) (g : ι → ℂ) (m : ι → (ℤ → ℕ) → ℝ)
    (hm : ∀ j, Measurable (m j)) (q : ι × ℤ) : Measurable (marked w g m q) :=
  ((w.continuous.measurable.comp (measurable_fst.add_const _)).mul_const _).mul
    (Complex.continuous_ofReal.measurable.comp ((hm q.1).comp measurable_snd))

theorem expectation_marked (hX : Measurable X) (hstat : Stationary P X)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (w : SchwartzMap ℝ ℂ)
    (hw : tsupport (SchwartzMap.fourierTransformCLM ℝ w) ⊆ Ioo (-2) 2) (hw₀ : ∫ t, w t = 1)
    (g : ι → ℂ) (hg : Summable (fun j => ‖g j‖))
    (m : ι → (ℤ → ℕ) → ℝ) (hm : ∀ j, Measurable (m j)) (hnon : ∀ j N, 0 ≤ m j N)
    {B : ℝ} (hB : ∀ j, Integrable (fun ω => m j (X ω).occupation) P ∧
      (∫ ω, m j (X ω).occupation ∂P) ≤ B) (Z : Ω → ℂ)
    (hsamp : ∀ᵐ ω ∂P, HasSum (fun q => marked w g m q (shiftEncode X q.2 ω)) (Z ω)) :
    (∫ ω, Z ω ∂P) = ∑' j : ι, g j * (2 * ((∫ ω, m j (X ω).occupation ∂P : ℝ) : ℂ)) := by
  classical
  obtain ⟨W,hW,Wpos,hwBound⟩ := shifted_schwartz_envelope w
  let U (q : ι × ℤ) (ω : Ω) := marked w g m q (X ω).encode
  let T (q : ι × ℤ) (ω : Ω) := marked w g m q (shiftEncode X q.2 ω)
  let A (q : ι × ℤ) := ‖g q.1‖ * W q.2
  have ma (q : ι × ℤ) : 0 ≤ A q := mul_nonneg (norm_nonneg _) (Wpos _)
  have su : Summable A :=
    hg.mul_of_nonneg hW (fun _ => norm_nonneg _) Wpos
  have hcomp (q : ι × ℤ) : StronglyMeasurable (marked w g m q) :=
    (measurable_marked w g m hm q).stronglyMeasurable
  have ub (q : ι × ℤ) : ∀ᵐ ω ∂P, ‖U q ω‖ ≤ A q * m q.1 (X ω).occupation := by
    filter_upwards [hl] with ω hc
    simp only [U,marked,Config.encode,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ m q.1 (X ω).occupation from hnon _ _)]
    calc
      _ ≤ W q.2 * ‖g q.1‖ * m q.1 (X ω).occupation := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (hwBound _ ((X ω).phase_recovers hc).1 _) (norm_nonneg _)) (hnon _ _)
      _ = _ := by dsimp [A]; ring
  have hi (q : ι × ℤ) : Integrable (U q) P :=
    ((hB q.1).1.const_mul (A q)).mono'
      ((hcomp q).comp_measurable (Config.measurable_encode.comp hX)).aestronglyMeasurable (ub q)
  have hiT (q : ι × ℤ) : Integrable (T q) P :=
    (integrable_shiftEncode_iff hX hstat q.2 (hcomp q)).mpr (hi q)
  have heT (q : ι × ℤ) : (∫ ω, T q ω ∂P) = (∫ ω, U q ω ∂P) :=
    integral_shiftEncode hX hstat q.2 (hcomp q)
  have heNorm (q : ι × ℤ) : (∫ ω, ‖T q ω‖ ∂P) = ∫ ω, ‖U q ω‖ ∂P :=
    integral_shiftEncode hX hstat q.2 (hcomp q).norm
  have sumNorm : Summable (fun q => ∫ ω, ‖U q ω‖ ∂P) := by
    apply Summable.of_norm_bounded (su.mul_right B)
    intro q
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ ω, A q * m q.1 (X ω).occupation ∂P :=
        integral_mono_ae (hi q).norm ((hB q.1).1.const_mul _) (ub q)
      _ ≤ A q * B := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hB q.1).2 (ma q)
  have sumInt := hasSum_integral_of_summable_integral_norm hi sumNorm
  have fiber (j : ι) :
      (∑' i : ℤ, ∫ ω, U (j,i) ω ∂P) =
        g j * (2 * ((∫ ω, m j (X ω).occupation ∂P : ℝ) : ℂ)) := by
    rw [integral_tsum_of_summable_integral_norm (fun i => hi (j,i)) (sumNorm.prod_factor j)]
    have loc (ω : Ω) :
        ∑' i : ℤ, U (j,i) ω = (2 * g j) * (m j (X ω).occupation : ℂ) := by
      unfold U marked Config.encode
      simp only [tsum_mul_right, Work2.poisson_half_strict w hw, hw₀, mul_one]
    simp_rw [loc]
    rw [integral_const_mul, integral_complex_ofReal]
    ring
  have hsamp' : ∀ᵐ ω ∂P, HasSum (fun q => T q ω) (Z ω) := by
    exact hsamp
  calc
    _ = ∫ ω, ∑' q, T q ω ∂P := integral_congr_ae (hsamp'.mono fun _ h => h.tsum_eq.symm)
    _ = ∑' q, ∫ ω, T q ω ∂P := (integral_tsum_of_summable_integral_norm hiT (by simpa only [heNorm] using sumNorm)).symm
    _ = ∑' q, ∫ ω, U q ω ∂P := tsum_congr heT
    _ = ∑' j : ι, ∑' i : ℤ, ∫ ω, U (j,i) ω ∂P :=
      sumInt.summable.tsum_prod' (fun j => sumInt.summable.prod_factor j)
    _ = _ := tsum_congr fiber

#print axioms expectation_marked
end Work2.Model
