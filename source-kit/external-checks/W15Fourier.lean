module

public import Work2.W14BumpRate
public import Work2.W9MomentMajorant
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped FourierTransform
namespace Work2.Arithmetic

/-! The same L¹ envelope controls both Fourier jets needed in the
translated explicit formula, independently of a compact support margin. -/
private theorem w15_envelope_mass :
    (∫ x : ℝ, (1+|x|)^(-(2:ℝ))) = 2 := by
  have he : (∫ x : ℝ in Ioi 0, (1+x)^(-(2:ℝ))) =
      ∫ y : ℝ in Ioi 1, y^(-(2:ℝ)) := by
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self ((Ioi (1:ℝ)).indicator (fun y => y^(-(2:ℝ)))) (1:ℝ)]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simp [Set.indicator, show 1 < 1+x ↔ 0<x by simp]
  rw [integral_comp_abs (f:=fun x => (1+x)^(-(2:ℝ))),he,integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

theorem effective_weighted_norm (g : SchwartzMap ℝ ℂ) {A : ℝ} (_hA : 0 ≤ A)
    (hg : ∀ x, ‖g x‖ ≤ A / (1+|x|)^4) (F : ℝ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h0 : ∀ x, 0≤F x) (hb : ∀ x, F x ≤ c * (1+|x|)^2 * ‖g x‖) :
    (∫ x, F x) ≤ c*A*2 := by
  have hi : Integrable (fun x : ℝ => (1+|x|)^(-(2:ℝ))) := by
    simpa only [Real.norm_eq_abs] using (integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=2) (by norm_num))
  refine (integral_mono_of_nonneg (ae_of_all _ h0) (hi.const_mul (c*A)) ?_).trans_eq ?_
  · refine ae_of_all _ fun x => ?_
    apply (hb x).trans
    apply (mul_le_mul_of_nonneg_left (hg x) (by positivity : 0 ≤ c * (1+|x|)^2)).trans_eq
    simp only [Real.rpow_neg (by positivity : 0≤1+|x|),Real.rpow_two]
    field_simp
  · rw [integral_const_mul,w15_envelope_mass]

theorem effective_l1 (g : SchwartzMap ℝ ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ x, ‖g x‖ ≤ A / (1+|x|)^4) :
    (∫ x, ‖g x‖) ≤ 2*A := by
  apply (effective_weighted_norm g hA hg (fun x => ‖g x‖) zero_le_one (fun _ => norm_nonneg _) ?_).trans_eq
  · ring
  · intro x
    apply le_mul_of_one_le_left (norm_nonneg _)
    rw [one_mul]
    exact one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg x))

theorem effective_mean (g : SchwartzMap ℝ ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ x, ‖g x‖ ≤ A / (1+|x|)^4) : ‖∫ x, g x‖ ≤ 2*A :=
  (norm_integral_le_integral_norm _).trans (effective_l1 g hA hg)

theorem effective_fourier (g : SchwartzMap ℝ ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ x, ‖g x‖ ≤ A / (1+|x|)^4) (x : ℝ) :
    ‖𝓕 (g : ℝ→ℂ) x‖ ≤ 2*A :=
  (Real.norm_fourier_le_integral_norm _ _).trans (effective_l1 g hA hg)

private theorem effective_fourier_jet (g : SchwartzMap ℝ ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ x, ‖g x‖ ≤ A / (1+|x|)^4) {j : ℕ} (hj : j ≤ 2) (x : ℝ) :
    ‖iteratedDeriv j (𝓕 (g : ℝ→ℂ)) x‖ ≤ 8^j*A*2 := by
  have hi (k : ℕ) : Integrable (fun y : ℝ => y^k • g y) := by
    apply (g.integrable_pow_mul volume k).mono' (by fun_prop)
    exact ae_of_all _ fun y => by rw [norm_smul,norm_pow]
  rw [Real.iteratedDeriv_fourier (N:=⊤) (fun k _ => hi k) le_top]
  apply (Real.norm_fourier_le_integral_norm _ _).trans
  apply effective_weighted_norm g hA hg _ (by positivity) (fun _ => norm_nonneg _)
  intro y
  simp only [norm_smul,norm_pow,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le,Complex.norm_I,mul_one]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mul_pow]
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_four]) _)
    _ (by positivity) (by positivity)
  exact (pow_le_pow_left₀ (abs_nonneg y) (le_add_of_nonneg_left zero_le_one) j).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg y)) hj)

theorem effective_deriv_fourier (g : SchwartzMap ℝ ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ x, ‖g x‖ ≤ A / (1+|x|)^4) (x : ℝ) :
    ‖deriv (𝓕 (g : ℝ→ℂ)) x‖ ≤ 16*A := by
  rw [← iteratedDeriv_one]
  exact (effective_fourier_jet g hA hg (by decide : 1≤2) x).trans_eq (by ring)

theorem effective_second_fourier (g : SchwartzMap ℝ ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ x, ‖g x‖ ≤ A / (1+|x|)^4) (x : ℝ) :
    ‖iteratedDeriv 2 (𝓕 (g : ℝ→ℂ)) x‖ ≤ 128*A :=
  (effective_fourier_jet g hA hg le_rfl x).trans_eq (by ring)

#print axioms effective_l1
#print axioms effective_mean
#print axioms effective_fourier
#print axioms effective_deriv_fourier
#print axioms effective_second_fourier
end Work2.Arithmetic
