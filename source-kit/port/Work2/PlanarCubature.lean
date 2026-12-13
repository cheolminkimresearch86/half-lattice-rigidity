module

public import Work2.MimicReference

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Tensorization and absolute convergence for the reduced three-point sine
quadrature. The planar Schwartz test may couple its two coordinates. -/
noncomputable section
open MeasureTheory Filter Set SchwartzMap
open scoped Topology FourierTransform
namespace Work2

private def envelope (x : ℝ) := (1+‖x‖)^(-(2:ℝ))

private theorem envelope_integrable : Integrable envelope :=
  integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=2) (by norm_num)

private theorem envelope_summable : Summable (fun k : ℤ => envelope ((k:ℝ)/2)) := by
  apply Summable.of_norm_bounded_eventually (((Real.summable_one_div_int_pow (p:=2)).mpr
    (by decide)).mul_left (4:ℝ))
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with k hk
  have h : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hpos : 0 < 1+|(k:ℝ)|/2 := by positivity
  rw [Real.norm_of_nonneg (show 0 ≤ envelope ((k:ℝ)/2) by unfold envelope; positivity)]
  simp only [envelope,Real.norm_eq_abs,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),Real.rpow_neg hpos.le,Real.rpow_two,← one_div,mul_one_div]
  apply (div_le_div_iff₀ (sq_pos_of_pos hpos) (sq_pos_of_ne_zero h)).mpr
  nlinarith [abs_nonneg (k:ℝ),sq_abs (k:ℝ)]

theorem sine_det_planar_of_slices (F : SchwartzMap (Model.Coordinates 2) ℂ) {δ : ℝ}
    (hδ : δ<1)
    (hrow : ∀ y : ℝ, ∃ f : SchwartzMap ℝ ℂ,
      (∀ x, f x = F ![x,y]) ∧ tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Icc (-δ) δ)
    (hcol : ∀ x : ℝ, ∃ f : SchwartzMap ℝ ℂ,
      (∀ y, f y = F ![x,y]) ∧ tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Icc (-δ) δ) :
    (∫ p : ℝ × ℝ, F ![p.1,p.2] * referenceThree p) =
      (1/4:ℂ) * ∑' k : ℤ × ℤ, F ![(k.1:ℝ)/2,(k.2:ℝ)/2] *
        referenceThree (((k.1:ℝ)/2),((k.2:ℝ)/2)) := by
  let H (p : ℝ × ℝ) := F ![p.1,p.2] * referenceThree p
  obtain ⟨K,hK,hF⟩ := Model.schwartz_product_decay F 2
  let C := 6*K
  have he (x : ℝ) : 0 ≤ envelope x := by dsimp [envelope]; positivity
  have hnn : 0 ≤ C := by dsimp [C]; positivity
  have hb (x y : ℝ) : ‖H (x,y)‖ ≤ C*envelope x*envelope y := by
    have ha := hF ![x,y]
    simp [Fin.prod_univ_two] at ha
    dsimp only [H]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ (K*(envelope x*envelope y))*6 := mul_le_mul (by simpa [envelope, mul_comm] using ha) (abs_referenceThree_le _) (abs_nonneg _)
        (mul_nonneg hK (mul_nonneg (he _) (he _)))
      _ = _ := by dsimp [C]; ring
  have hmeas : Measurable H := by
    apply Measurable.mul _ (Complex.continuous_ofReal.measurable.comp referenceThree_measurable)
    apply F.continuous.measurable.comp
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> first | exact measurable_fst | exact measurable_snd
  have hi : Integrable H := ((envelope_integrable.const_mul C).mul_prod envelope_integrable).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun p => hb _ _)
  have hrowInt (j : ℤ) : Integrable (fun y => H ((j:ℝ)/2,y)) :=
    (envelope_integrable.const_mul (C*envelope ((j:ℝ)/2))).mono'
      ((hmeas.comp measurable_prodMk_left).aestronglyMeasurable) (ae_of_all _ fun y => hb _ _)
  have hsum : Summable (fun j : ℤ => ∫ y, ‖H ((j:ℝ)/2,y)‖) := by
    apply Summable.of_nonneg_of_le (fun j => integral_nonneg fun y => norm_nonneg _)
      (f := fun j : ℤ => C*envelope ((j:ℝ)/2)*(∫ y, envelope y)) _ ((envelope_summable.mul_left C).mul_right _)
    intro j
    simpa [integral_const_mul] using integral_mono (hrowInt j).norm
      (envelope_integrable.const_mul (C*envelope ((j:ℝ)/2))) (fun y => hb _ _)
  have hg : Summable (fun k : ℤ × ℤ => H (((k.1:ℝ)/2),((k.2:ℝ)/2))) := by
    exact Summable.of_norm_bounded ((envelope_summable.mul_left C).mul_of_nonneg
      envelope_summable (fun _ => mul_nonneg hnn (he _)) (fun _ => he _)) (fun k => hb _ _)
  have hr (y : ℝ) : (∫ x, H (x,y)) = (1/2:ℂ)*∑' i : ℤ, H ((i:ℝ)/2,y) := by
    obtain ⟨g,hg,hb⟩ := hrow y
    have h := sine_det_line_quadrature g hδ hb y
    simp_rw [hg] at h
    dsimp [H]; linear_combination -h/2
  have hc (i : ℤ) : (∫ y, H ((i:ℝ)/2,y)) = (1/2:ℂ)*∑' j : ℤ, H (((i:ℝ)/2),((j:ℝ)/2)) := by
    obtain ⟨g,hg,hb⟩ := hcol ((i:ℝ)/2)
    have h := sine_det_line_quadrature g hδ hb ((i:ℝ)/2)
    simp_rw [hg,referenceThree_swap _ ((i:ℝ)/2)] at h
    dsimp [H]; linear_combination -h/2
  change (∫ p, H p ∂volume.prod volume) = (1/4:ℂ) * ∑' k : ℤ × ℤ, H (((k.1:ℝ)/2),((k.2:ℝ)/2))
  rw [integral_prod_symm H hi,hg.tsum_prod]
  simp_rw [hr]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hrowInt hsum]
  simp_rw [hc,tsum_mul_left]
  ring

#print axioms sine_det_planar_of_slices
end Work2
