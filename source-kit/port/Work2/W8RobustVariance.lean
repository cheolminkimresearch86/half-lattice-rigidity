module

public import Work2.W8RobustGram
public import Work2.W8RobustSincIntegral
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Quantitative four-distinct-label variance estimate. Integrating the
squared cross-block sinc in the second anchor gives exactly one. -/
open MeasureTheory Set
noncomputable section
namespace Work2.W8

def pairCovarianceDensity (a u b v : ℝ) : ℝ :=
  Model.sineDensity ![a,a+u,b,b+v] - (1-sineKernel u^2)*(1-sineKernel v^2)

private theorem cross_bound (a u b v : ℝ) :
    |pairCovarianceDensity a u b v| ≤
      4*(sineKernel (a-b)^2+sineKernel ((a-v)-b)^2+sineKernel ((a+u)-b)^2+sineKernel ((a+u-v)-b)^2) := by
  have h := sineDensity_block_bound ![a,a+u,b,b+v]
  change |Model.sineDensity ![a,a+u,b,b+v] - (1-sineKernel (a-(a+u))^2)*(1-sineKernel (b-(b+v))^2)| ≤
    4*(sineKernel (a-b)^2+sineKernel (a-(b+v))^2+sineKernel (a+u-b)^2+sineKernel (a+u-(b+v))^2) at h
  simpa only [pairCovarianceDensity,show a-(a+u) = -u by ring,show b-(b+v) = -v by ring,
    show a-(b+v)=a-v-b by ring,show a+u-(b+v)=a+u-v-b by ring, sineKernel_neg] using h

/-- The three unintegrated window factors are bounded by B; the second
anchor is integrated without imposing any cutoff on either edge gap. -/
theorem integrate_cross_block (v : ℝ → ℝ) {B : ℝ} (hv : ∀ x, |v x|≤B)
    (a u w L : ℝ) :
    |∫ b : ℝ, (v ((a+u)/L)*v (b/L)*v ((b+w)/L))*pairCovarianceDensity a u b w| ≤ 16*B^3 := by
  let G (p b : ℝ) := sineKernel (p-b)^2
  have hG (p : ℝ) : Integrable (G p) := integrable_sineKernel_sq.comp_sub_left p
  have hI (p : ℝ) : (∫ b, G p b)=1 :=
    (integral_sub_left_eq_self (fun b=>sineKernel b^2) volume p).trans integral_sineKernel_sq
  let Q b := G a b + G (a-w) b + G (a+u) b + G (a+u-w) b
  have hQ : Integrable Q := (((hG _).add (hG _)).add (hG _)).add (hG _)
  have hIQ : (∫ b, Q b)=4 := by
    dsimp only [Q]
    rw [integral_add (f:=fun b=>G a b+G (a-w) b+G (a+u) b) (((hG _).add (hG _)).add (hG _)) (hG _),
      integral_add (f:=fun b=>G a b+G (a-w) b) ((hG _).add (hG _)) (hG _),
      integral_add (hG a) (hG (a-w))]
    simp only [hI]; norm_num
  have hn : 0≤B := (abs_nonneg _).trans (hv 0)
  rw [← Real.norm_eq_abs]
  have hx : (∫ b, 4*B^3*Q b) = 16*B^3 := by rw [integral_const_mul,hIQ];ring
  rw [←hx]
  apply norm_integral_le_of_norm_le (hQ.const_mul _)
  filter_upwards with b
  simp only [Real.norm_eq_abs,abs_mul]
  calc
    _ ≤ (B*B*B)*(4*Q b) := by
      apply mul_le_mul _ (cross_bound a u b w) (abs_nonneg _) (by positivity)
      gcongr <;> apply hv
    _ = _ := by ring

/-- The full four-distinct centered contribution, in anchor and gap
coordinates with the original L⁻² normalization. -/
theorem four_distinct_variance_bound (v f : ℝ → ℝ) (hvi : Integrable v) (hf : Integrable f)
    {B L : ℝ} (hv : ∀ x, |v x| ≤ B) (hL : 0<L) :
    |(∫ a : ℝ, ∫ u : ℝ, ∫ w : ℝ,
      (v (a/L)*f u*f w)*(∫ b : ℝ, (v ((a+u)/L)*v (b/L)*v ((b+w)/L))*pairCovarianceDensity a u b w)) / L^2|
      ≤ (16*B^3/L) * (∫ a, |v a|) * (∫ u, |f u|)^2 := by
  let H a u w := (v (a/L)*f u*f w)*(∫ b : ℝ,
    (v ((a+u)/L)*v (b/L)*v ((b+w)/L))*pairCovarianceDensity a u b w)
  let N := ∫ u, |f u|
  have hN : 0 ≤ N := integral_nonneg (fun _ => abs_nonneg _)
  have hB : 0≤B := (abs_nonneg _).trans (hv 0)
  have hinner (a u : ℝ) : |∫ w, H a u w| ≤ (|v (a/L)| * |f u| * (16*B^3))*N := by
    rw [← integral_const_mul,←Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hf.abs.const_mul _)
    filter_upwards with w
    simp only [H,Real.norm_eq_abs,abs_mul]
    calc
      _ ≤ (|v (a/L)| * |f u| * |f w|)*(16*B^3) :=
        mul_le_mul_of_nonneg_left (integrate_cross_block v hv a u w L) (by positivity)
      _ = _ := by ring
  have hmiddle (a : ℝ) : |∫ u, ∫ w, H a u w| ≤ (|v (a/L)| * (16*B^3)*N)*N := by
    rw [← integral_const_mul,←Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hf.abs.const_mul _)
    filter_upwards with u
    rw [Real.norm_eq_abs]
    exact (hinner a u).trans_eq (by ring)
  have hviL : Integrable (fun a : ℝ => |v (a/L)|) :=
    hvi.abs.comp_div hL.ne'
  have houter : |∫ a, ∫ u, ∫ w, H a u w| ≤ (∫ a : ℝ, |v (a/L)|)*(16*B^3*N^2) := by
    rw [←integral_mul_const,←Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hviL.mul_const _)
    filter_upwards with a
    rw [Real.norm_eq_abs]
    exact (hmiddle a).trans_eq (by ring)
  change |(∫ a, ∫ u, ∫ w, H a u w)/L^2| ≤ _
  rw [abs_div,abs_of_pos (sq_pos_of_pos hL),div_le_iff₀ (sq_pos_of_pos hL)]
  rw [Measure.integral_comp_div (fun a => |v a|),abs_of_pos hL,smul_eq_mul] at houter
  exact houter.trans_eq (by dsimp [N]; field_simp <;> ring)

#print axioms integrate_cross_block
#print axioms four_distinct_variance_bound
end Work2.W8
