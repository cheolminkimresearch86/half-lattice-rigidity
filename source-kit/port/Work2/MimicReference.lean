module

public import Work2.SincSampling
public import Work2.ReferenceNull
public import Work2.FactorialSummability

@[expose] public section

/-! Exact half-grid sampling of the three-point sine determinant against
an arbitrary coupled planar test with strict coordinate bandwidths. -/
noncomputable section
open MeasureTheory Filter Set SchwartzMap
open scoped Topology FourierTransform
namespace Work2

private structure LineQuadrature (g : ℝ → ℂ) : Prop where
  integ : Integrable g
  samples : Summable (fun k : ℤ => g ((k:ℝ)/2))
  value : (∑' k : ℤ, g ((k:ℝ)/2)) = 2 * ∫ x, g x

private theorem LineQuadrature.sub {f g} (hf : LineQuadrature f) (hg : LineQuadrature g) :
    LineQuadrature (fun x => f x-g x) :=
  ⟨hf.integ.sub hg.integ,hf.samples.sub hg.samples,by
    rw [hf.samples.tsum_sub hg.samples,integral_sub hf.integ hg.integ,hf.value,hg.value]; ring⟩

private theorem LineQuadrature.add {f g} (hf : LineQuadrature f) (hg : LineQuadrature g) :
    LineQuadrature (fun x => f x+g x) :=
  ⟨hf.integ.add hg.integ,hf.samples.add hg.samples,by
    rw [hf.samples.tsum_add hg.samples,integral_add hf.integ hg.integ,hf.value,hg.value]; ring⟩

private theorem LineQuadrature.mul_const {f} (hf : LineQuadrature f) (a : ℂ) :
    LineQuadrature (fun x => f x*a) :=
  ⟨hf.integ.mul_const a,hf.samples.mul_right a,by rw [tsum_mul_right,integral_mul_const,hf.value]; ring⟩

private theorem sinc_line (f : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hf : tsupport (fourierTransformCLM ℝ f) ⊆ Icc (-δ) δ)
    (L : AffineFactors) (hL : δ+sincWidth L<2) :
    LineQuadrature (fun x => f x * sincFactors L x) := by
  have hb (x : ℝ) : ‖f x * sincFactors L x‖ ≤ ‖f x‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (factors_norm_le _ _)
  refine ⟨f.integrable.norm.mono' (f.continuous.mul (factors_continuous L)).aestronglyMeasurable
    (ae_of_all _ hb), Summable.of_norm_bounded (summable_half_samples f).norm (fun k => hb _), ?_⟩
  simpa [modulation] using poisson_affine_sinc f hf L 0 (by simpa using hL)

theorem sine_det_line_quadrature (f : SchwartzMap ℝ ℂ) {δ : ℝ} (hδ : δ<1)
    (hf : tsupport (fourierTransformCLM ℝ f) ⊆ Icc (-δ) δ) (y : ℝ) :
    (∑' k : ℤ, f ((k:ℝ)/2) * referenceThree (((k:ℝ)/2),y)) =
      2 * ∫ x, f x * referenceThree (x,y) := by
  have hnil := sinc_line f hf [] (by simp [sincWidth]; linarith)
  have hxx := sinc_line f hf [(1,0),(1,0)] (by norm_num [sincWidth]; linarith)
  have hxy := sinc_line f hf [(1,-y),(1,-y)] (by norm_num [sincWidth]; linarith)
  have hcross := sinc_line f hf [(1,0),(1,-y)] (by norm_num [sincWidth]; linarith)
  let D (x : ℝ) := f x * sincFactors [] x * (1-(sineKernel y:ℂ)^2) -
      f x*sincFactors [(1,0),(1,0)] x - f x*sincFactors [(1,-y),(1,-y)] x +
      (f x*sincFactors [(1,0),(1,-y)] x)*(2*sineKernel y)
  have hh : LineQuadrature D :=
    (((hnil.mul_const _).sub hxx).sub hxy).add (hcross.mul_const _)
  have he (x : ℝ) : D x = f x*(referenceThree (x,y):ℂ) := by
    simp [D,referenceThree_eq,realTriple,sincFactors,sub_eq_add_neg]
    ring
  simpa only [he] using hh.value

theorem referenceThree_swap (x y : ℝ) : referenceThree (x,y) = referenceThree (y,x) := by
  have h : sineKernel (y-x) = sineKernel (x-y) := by rw [← sineKernel_neg (x-y)]; congr 1; ring
  simp [referenceThree_eq,realTriple,h]
  ring

/-- On three distinct half-grid sites the determinant's three-cycle term
vanishes because two of the indices have the same parity. -/
theorem referenceThree_distinct_grid (i j : ℤ) (hi : i≠0) (hj : j≠0) (hij : i≠j) :
    referenceThree (((i:ℝ)/2),((j:ℝ)/2)) =
      1-(halfSine i)^2-(halfSine j)^2-(halfSine (i-j))^2 := by
  have h := halfSine_triangle_distinct_zero 0 i j (Ne.symm hi) (Ne.symm hj) hij
  have hs : halfSine (j-i) = halfSine (i-j) := by rw [← halfSine_neg (i-j)]; congr 1; omega
  simp only [triangleKernel,sub_zero,hs] at h
  rw [referenceThree_eq]
  change _ = _
  simp [halfSine,realTriple, sub_div] at h ⊢
  exact h

#print axioms sine_det_line_quadrature
#print axioms referenceThree_distinct_grid
end Work2
