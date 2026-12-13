module

public import Work2.W13PhysicalPrime
public import Work2.W9PhysicalCellMoments
public import Work2.W9ExplicitAssembly

@[expose] public section

/-! The translated formula and proved prime moments control the actual signed
occurrence statistic on the full broad height interval. -/
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform Topology ComplexConjugate ENNReal
namespace Work2.Arithmetic

private theorem majorize_power {x y B : ℝ} (hx : 0≤x) (hy : 0≤y) (hB : 0≤B)
    (h : x ≤ B+y) (m : ℕ) :
    (ENNReal.ofReal x)^m ≤ ENNReal.ofReal ((2*B)^m) +
      ENNReal.ofReal ((2:ℝ)^m) * (ENNReal.ofReal y)^m := by
  rw [←ENNReal.ofReal_pow hx,←ENNReal.ofReal_pow hy,←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by positivity),←mul_pow]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total y B with h'|h'
  · exact (pow_le_pow_left₀ hx (show x≤2*B by linarith) m).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_left₀ hx (show x≤2*y by linarith) m).trans (le_add_of_nonneg_left (by positivity))

private theorem broad_moment_domination {T B D : ℝ} (hT : 0<T) (hB : 0≤B) (hD : 0≤D)
    (m : ℕ) (Z P : ℝ→ℂ) (hZ : ∀ s∈Ioc (T/4) (4*T), ‖Z s‖ ≤ B+‖P s‖)
    (hP : (∫⁻ s in Ioc (T/4) (4*T),(ENNReal.ofReal ‖P s‖)^m) ≤ ENNReal.ofReal T * ENNReal.ofReal D) :
    (∫⁻ s in Ioc (T/4) (4*T),(ENNReal.ofReal ‖Z s‖)^m) ≤
      ENNReal.ofReal T * ENNReal.ofReal (4*(2*B)^m + 2^m*D) := by
  have hlen : volume (Ioc (T/4) (4*T)) ≤ ENNReal.ofReal T * ENNReal.ofReal 4 := by
    rw [Real.volume_Ioc,←ENNReal.ofReal_mul hT.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc
    _ ≤ ∫⁻ s in Ioc (T/4) (4*T), ENNReal.ofReal ((2*B)^m) +
        ENNReal.ofReal ((2:ℝ)^m)*(ENNReal.ofReal ‖P s‖)^m := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
      exact majorize_power (norm_nonneg _) (norm_nonneg _) hB (hZ s hs) m
    _ ≤ ENNReal.ofReal ((2*B)^m) * (ENNReal.ofReal T * ENNReal.ofReal 4) +
        ENNReal.ofReal ((2:ℝ)^m) * (ENNReal.ofReal T * ENNReal.ofReal D) := by
      rw [lintegral_add_left measurable_const, setLIntegral_const,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact add_le_add (mul_le_mul_right hlen _) (mul_le_mul_right hP _)
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),
        ENNReal.ofReal_mul (by positivity : (0:ℝ)≤2^m),mul_add]
      ac_rfl

theorem physicalZeroStatistic_broad_even (h : normalizedCounting)
    (hw : TranslatedExplicitFormula h) (g : SchwartzMap ℝ ℂ) {b : ℝ} (hb : 0≤b)
    (hs : tsupport (𝓕 (g:ℝ→ℂ)) ⊆ Icc (-b) b)
    (hg : ∀ x, conj (g x) = g x) {m : ℕ} (hm : Even m) (hband : (m:ℝ)*b < 2) :
    ∃ D : ℝ, 0≤D ∧ ∀ᶠ T : ℝ in atTop,
      (∫⁻ s in Ioc (T/4) (4*T), (ENNReal.ofReal ‖physicalZeroStatistic h g s T‖)^m) ≤
        ENNReal.ofReal T * ENNReal.ofReal D := by
  obtain ⟨D,hD,hprime⟩ := primeSeries_broad_even g hb hs hg hm hband
  obtain ⟨C,hC,hform⟩ := hw g b (1/4) 4 hb (by norm_num) (by norm_num) hs
  let B := C+‖∫ x : ℝ, g x‖
  have hB : 0≤B := by unfold B; positivity
  refine ⟨4*(2*B)^m + 2^m*D,by positivity,?_⟩
  filter_upwards [hprime,eventually_ge_atTop (Real.exp 7)] with T hP ht
  have hT := (Real.exp_pos _).trans_le ht
  have hlog : 1 ≤ Real.log T := by
    have H := Real.log_le_log (Real.exp_pos _) ht
    rw [Real.log_exp] at H
    linarith
  apply broad_moment_domination hT hB hD m (fun s => physicalZeroStatistic h g s T)
    (primeSeries T (𝓕 (g:ℝ→ℂ))) _ hP
  intro s hs'
  have hss : s∈Icc (1/4*T) (4*T) := ⟨by linarith [hs'.1],hs'.2⟩
  have he := (hform T ht s hss).2.trans (div_le_self hC hlog)
  let z := physicalZeroStatistic h g s T
  let i := ∫ x : ℝ,g x
  let p := primeSeries T (𝓕 (g:ℝ→ℂ)) s
  have ht₁ := norm_sub_le_norm_sub_add_norm_sub z i 0
  have ht₂ := norm_sub_le_norm_sub_add_norm_sub (z-i) p 0
  rw [sub_zero,sub_zero] at ht₁ ht₂
  change ‖z-i-p‖ ≤ C at he
  change ‖z‖ ≤ C+‖i‖+‖p‖
  linarith

theorem centeredPhysicalMajorant_eq_norm (h : normalizedCounting) {T : ℝ}
    (hT : 0<Real.log T) (m : ℕ) (hm : 0<m) (s : ℝ) :
    centeredPhysicalMajorant h m (Real.log T/(2*Real.pi)) s =
    ENNReal.ofReal ‖physicalZeroStatistic h (momentMajorant m hm) s T‖ := by
  let f := fun p : FullSigned => momentWeight m ((Real.log T/(2*Real.pi))*(fullSignedHeight h p-s))
  have hn (p : FullSigned) : 0≤f p := momentWeight_nonneg _ _
  have hf : Summable f := by
    apply Complex.summable_ofReal.mp
    simpa only [f,momentMajorant_apply] using physical_zero_summable h (momentMajorant m hm) hT s
  have he : physicalZeroStatistic h (momentMajorant m hm) s T = ((∑' p,f p):ℝ) := by
    simp only [physicalZeroStatistic,momentMajorant_apply,Complex.ofReal_tsum,f]
  rw [he, Complex.norm_of_nonneg (tsum_nonneg hn),ENNReal.ofReal_tsum_of_nonneg hn hf]
  rfl

/-- The chosen strict test at degree m uses total bandwidth 51/100. -/
theorem centeredPhysicalMajorant_broad_even (h : normalizedCounting)
    (hw : TranslatedExplicitFormula h) {n : ℕ} (hn : 0<n) :
    ∃ D : ℝ, 0≤D ∧ ∀ᶠ T : ℝ in atTop, (∫⁻ s in Ioc (T/4) (4*T),
      (centeredPhysicalMajorant h (2*n) (Real.log T/(2*Real.pi)) s)^(2*n)) ≤
        ENNReal.ofReal T * ENNReal.ofReal D := by
  let m := 2*n
  have hm : 0<m := by unfold m; omega
  have he : Even m := ⟨n, by unfold m;omega⟩
  have hpos : 0<(m:ℝ) := by positivity
  have hband : (m:ℝ)*(51/(100*m)) < 2 := by
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity)];linarith
  have hr (x : ℝ) : conj (momentMajorant m hm x) = momentMajorant m hm x := by
    rw [momentMajorant_apply,Complex.conj_ofReal]
  obtain ⟨D,hD,hM⟩ := physicalZeroStatistic_broad_even h hw (momentMajorant m hm)
    (by positivity) (momentMajorant_band _ _) hr he hband
  refine ⟨D,hD,?_⟩
  filter_upwards [hM,eventually_gt_atTop (1:ℝ)] with T ht hT
  simp_rw [centeredPhysicalMajorant_eq_norm h (Real.log_pos hT) (2*n) hm]
  exact ht

#print axioms physicalZeroStatistic_broad_even
#print axioms centeredPhysicalMajorant_eq_norm
#print axioms centeredPhysicalMajorant_broad_even
end Work2.Arithmetic
