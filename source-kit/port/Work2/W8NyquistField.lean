module

public import Work2.W8PositiveWeights

@[expose] public section

/-! Fourier shift and scaling for the L-normalized random Fourier field. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform ComplexConjugate Topology
namespace Work2.W8
open Model

def modulatedWindow (L : ℝ) (g : ℝ → ℂ) (x : ℝ) :=
  ((L⁻¹:ℝ):ℂ) * (g (x/L)*modulation 1 x)

theorem modulatedWindow_fourier (g : ℝ → ℂ) {L : ℝ} (hL : 0<L) (ξ : ℝ) :
    𝓕 (modulatedWindow L g) ξ = 𝓕 g (L*(ξ-1)) := by
  rw [fourier_wave,fourier_wave]
  let F (x : ℝ) := g x*modulation (L*(ξ-1)) (-x)
  have he (x : ℝ) : modulatedWindow L g x*modulation ξ (-x) = ((L⁻¹:ℝ):ℂ)*F (x/L) := by
    have h : modulation 1 x*modulation ξ (-x)=modulation (L*(ξ-1)) (-(x/L)) := by
      unfold modulation
      rw [←Complex.exp_add]
      congr 1
      push_cast
      field_simp [hL.ne'] <;> ring
    dsimp only [modulatedWindow,F]
    rw [←h];ring
  simp_rw [he,integral_const_mul,Measure.integral_comp_div,abs_of_pos hL,Complex.real_smul]
  have he' : ((L⁻¹:ℝ):ℂ)*(L:ℂ)=1 := by norm_cast;field_simp
  rw [←mul_assoc,he',one_mul]

theorem modulatedWindow_continuous {g : ℝ → ℂ} (hc : Continuous g) (L : ℝ) : Continuous (modulatedWindow L g) := by
  unfold modulatedWindow modulation;fun_prop

theorem modulatedWindow_integrable {g : ℝ → ℂ} (hc : Continuous g) (hg : Integrable g) {L : ℝ} (hL : 0<L) :
    Integrable (modulatedWindow L g) := by
  apply (((hg.comp_div hL.ne').norm).const_mul L⁻¹).mono' (modulatedWindow_continuous hc L).aestronglyMeasurable
  exact ae_of_all _ fun x => by simp [modulatedWindow,Real.norm_eq_abs,abs_of_pos hL]

theorem modulatedWindow_envelope {g : ℝ → ℂ} {L : ℝ} (hL : 0<L) (he : HasCellEnvelope (fun x => g (x/L))) :
    HasCellEnvelope (modulatedWindow L g) := by
  obtain ⟨W,hs,h0,hb⟩ := he
  refine ⟨fun j => L⁻¹*W j,hs.mul_left _,fun j => mul_nonneg (by positivity) (h0 j),?_⟩
  intro j x hx
  simpa [modulatedWindow,Real.norm_eq_abs,abs_of_pos hL] using
    mul_le_mul_of_nonneg_left (hb j x hx) (inv_nonneg.mpr hL.le)

theorem modulatedWindow_band {g : ℝ → ℂ} {L γ : ℝ} (hL : 0<L) (hscale : 10/γ≤L) (hγ : 0<γ)
    (hs : tsupport (𝓕 g) ⊆ Icc (-(1/2):ℝ) (1/2)) {ξ : ℝ}
    (hξ : 𝓕 (modulatedWindow L g) ξ ≠ 0) : |ξ-1|≤γ/20 := by
  rw [modulatedWindow_fourier g hL] at hξ
  have hh := abs_le.mpr (hs (subset_tsupport _ hξ))
  rw [abs_mul,abs_of_pos hL] at hh
  rw [div_le_iff₀ hγ] at hscale
  nlinarith [mul_nonneg hL.le (abs_nonneg (ξ-1)),mul_le_mul_of_nonneg_right hscale (abs_nonneg (ξ-1)),
    mul_le_mul_of_nonneg_left hh hγ.le]

theorem waveWeight_square {g : ℝ → ℂ} (hg : Integrable g) (habs : (∫ x, ‖g x‖)≤1) (ξ : ℝ) :
    ‖𝓕 g ξ‖^2≤1 := by
  rw [fourier_wave]
  apply pow_le_one₀ (norm_nonneg _) _
  simpa only [norm_mul,norm_modulation,mul_one] using
    (norm_integral_le_integral_norm (fun x => g x * modulation ξ (-x))).trans (by simpa only [norm_mul,norm_modulation,mul_one] using! habs)

#print axioms modulatedWindow_fourier
#print axioms modulatedWindow_band
end Work2.W8
