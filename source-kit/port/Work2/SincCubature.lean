module

public import Work2.SincSampling
public import Work2.ReferenceNull

@[expose] public section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set SchwartzMap

namespace Work2

abbrev PlaneFactors := List (ℝ × ℝ)

noncomputable def planeProduct : PlaneFactors → ℝ × ℝ → ℝ
  | [], _ => 1
  | (a,b)::L,z => sineKernel (a*z.1+b*z.2) * planeProduct L z

private theorem plane_abs (L : PlaneFactors) (z : ℝ × ℝ) : |planeProduct L z| ≤ 1 := by
  induction L with
  | nil => simp [planeProduct]
  | cons ab L ih =>
    rcases ab with ⟨a,b⟩
    rw [planeProduct, abs_mul]
    exact mul_le_one₀ (abs_sineKernel_le_one _) (abs_nonneg _) ih

private theorem plane_cont (L : PlaneFactors) : Continuous (planeProduct L) := by
  induction L with
  | nil => exact continuous_const
  | cons ab L ih =>
    rcases ab with ⟨a,b⟩
    dsimp only [planeProduct]; fun_prop

noncomputable def planeWidthX : PlaneFactors → ℝ
  | [] => 0
  | (a,_)::L => |a|/2 + planeWidthX L

noncomputable def planeWidthY : PlaneFactors → ℝ
  | [] => 0
  | (_,b)::L => |b|/2 + planeWidthY L

private lemma plane_row (L : PlaneFactors) (x y : ℝ) :
    (planeProduct L (x,y) : ℂ) = sincFactors (L.map fun ab => (ab.1,ab.2*y)) x := by
  induction L with
  | nil => simp [planeProduct,sincFactors]
  | cons ab L ih =>
    rcases ab with ⟨a,b⟩
    simp [planeProduct,sincFactors,ih]

private lemma plane_col (L : PlaneFactors) (x y : ℝ) :
    (planeProduct L (x,y) : ℂ) = sincFactors (L.map fun ab => (ab.2,ab.1*x)) y := by
  induction L with
  | nil => simp [planeProduct,sincFactors]
  | cons ab L ih =>
    rcases ab with ⟨a,b⟩
    simp [planeProduct,sincFactors,ih,add_comm]

private lemma width_row (L : PlaneFactors) (y : ℝ) :
    sincWidth (L.map fun ab => (ab.1,ab.2*y)) = planeWidthX L := by
  induction L with
  | nil => rfl
  | cons ab L ih => rcases ab with ⟨a,b⟩; simp [sincWidth,planeWidthX,ih]

private lemma width_col (L : PlaneFactors) (x : ℝ) :
    sincWidth (L.map fun ab => (ab.2,ab.1*x)) = planeWidthY L := by
  induction L with
  | nil => rfl
  | cons ab L ih => rcases ab with ⟨a,b⟩; simp [sincWidth,planeWidthY,ih]

private theorem real_plane_slice (f : SchwartzMap ℝ ℂ) (φ P : ℝ → ℝ)
    (hφ : ∀ x, f x = (φ x : ℂ)) (L : AffineFactors) (hP : ∀ x, (P x:ℂ) = sincFactors L x)
    {δ : ℝ} (hf : tsupport (fourierTransformCLM ℝ f) ⊆ Icc (-δ) δ)
    (hδ : δ + sincWidth L < 2) :
    (∫ x, φ x * P x) = (1/2) * ∑' j : ℤ, φ ((j:ℝ)/2) * P ((j:ℝ)/2) := by
  have h := poisson_affine_sinc f hf L 0 (by simpa using hδ)
  simp only [modulation, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one] at h
  simp_rw [hφ, ← hP, ← Complex.ofReal_mul] at h
  rw [← Complex.ofReal_tsum, integral_complex_ofReal] at h
  have hh : (∑' j : ℤ, φ ((j:ℝ)/2)*P ((j:ℝ)/2)) = 2 * ∫ x, φ x*P x := by exact_mod_cast h
  linarith

noncomputable abbrev GridX (j : ℤ) : ℝ := (j:ℝ)/2

structure GridExact (F : ℝ × ℝ → ℝ) : Prop where
  integ : Integrable F
  summ : Summable fun j : ℤ × ℤ => F (GridX j.1,GridX j.2)
  value : (∫ z, F z) = (1/4) * ∑' j : ℤ × ℤ, F (GridX j.1,GridX j.2)

theorem GridExact.add {F G : ℝ × ℝ → ℝ} (hf : GridExact F) (hg : GridExact G) :
    GridExact (fun z => F z + G z) :=
  ⟨hf.integ.add hg.integ, hf.summ.add hg.summ, by
    rw [integral_add hf.integ hg.integ, hf.summ.tsum_add hg.summ,hf.value,hg.value]
    ring⟩

theorem GridExact.sub {F G : ℝ × ℝ → ℝ} (hf : GridExact F) (hg : GridExact G) :
    GridExact (fun z => F z - G z) :=
  ⟨hf.integ.sub hg.integ, hf.summ.sub hg.summ, by
    rw [integral_sub hf.integ hg.integ, hf.summ.tsum_sub hg.summ,hf.value,hg.value]
    ring⟩

theorem GridExact.const_mul {F : ℝ × ℝ → ℝ} (c : ℝ) (hf : GridExact F) :
    GridExact (fun z => c*F z) :=
  ⟨hf.integ.const_mul c, hf.summ.mul_left c, by rw [integral_const_mul,tsum_mul_left,hf.value]; ring⟩

theorem plane_sampling (f : SchwartzMap ℝ ℂ) {φ : ℝ → ℝ} (hc : Continuous φ)
    (hφ : ∀ x, f x = (φ x:ℂ)) {δ : ℝ} (hf : tsupport (fourierTransformCLM ℝ f) ⊆ Icc (-δ) δ)
    (L : PlaneFactors) (hx : δ + planeWidthX L < 2) (hy : δ + planeWidthY L < 2) :
    GridExact (fun z : ℝ × ℝ => φ z.1*φ z.2*planeProduct L z) := by
  let F := fun z : ℝ × ℝ => φ z.1*φ z.2*planeProduct L z
  have hFc : Continuous F := (hc.comp continuous_fst |>.mul (hc.comp continuous_snd)).mul (plane_cont L)
  have hm (x : ℝ) : |φ x| = ‖f x‖ := by rw [hφ,Complex.norm_real,Real.norm_eq_abs]
  have hbd (z : ℝ × ℝ) : ‖F z‖ ≤ ‖f z.1‖ * ‖f z.2‖ := by
    rw [Real.norm_eq_abs,show F z = φ z.1 * φ z.2 * planeProduct L z from rfl,abs_mul,abs_mul,hm,hm]
    exact mul_le_of_le_one_right (by positivity) (plane_abs _ _)
  have hi : Integrable F := (f.integrable.norm.mul_prod f.integrable.norm).mono'
    hFc.aestronglyMeasurable (ae_of_all _ hbd)
  have hslice (j : ℤ) : Integrable fun y => F (GridX j,y) :=
    (f.integrable.norm.const_mul ‖f (GridX j)‖).mono'
      ((hFc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun y => hbd (GridX j,y))
  have hσ := (summable_half_samples f).norm
  have hss : Summable fun j : ℤ => ∫ y, ‖F (GridX j,y)‖ := by
    apply Summable.of_norm_bounded (hσ.mul_right (∫ y, ‖f y‖))
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (integral_mono (hslice j).norm (f.integrable.norm.const_mul _) (fun y => hbd (GridX j,y))).trans_eq
      (integral_const_mul _ _)
  have hs : Summable (fun j : ℤ × ℤ => F (GridX j.1,GridX j.2)) :=
    Summable.of_norm_bounded (hσ.mul_of_nonneg hσ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
      (fun j => hbd (GridX j.1,GridX j.2))
  refine ⟨hi, hs, half_grid_quadrature_of_slices F hi hslice hss hs ?_ ?_⟩
  · intro y
    have hh := real_plane_slice f φ (fun x => planeProduct L (x,y)) hφ _ (fun x => plane_row L x y)
      hf (by simpa only [width_row] using hx)
    have h (x : ℝ) : F (x,y) = φ y * (φ x * planeProduct L (x,y)) := by dsimp [F]; ring
    simp_rw [h,integral_const_mul,tsum_mul_left,hh]
    ring
  · intro j
    have hh := real_plane_slice f φ (fun y => planeProduct L (GridX j,y)) hφ _ (fun y => plane_col L (GridX j) y)
      hf (by simpa only [width_col] using hy)
    have h (y : ℝ) : F (GridX j,y) = φ (GridX j) * (φ y * planeProduct L (GridX j,y)) := by dsimp [F]; ring
    simp_rw [h,integral_const_mul,tsum_mul_left,hh]
    ring

#print axioms Work2.plane_sampling
#print axioms Work2.GridExact.add
#print axioms Work2.GridExact.sub
#print axioms Work2.GridExact.const_mul

end Work2
