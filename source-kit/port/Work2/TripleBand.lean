module

public import Work2.TripleLimit
public import Work2.Confinement

@[expose] public section

/-! A compact frequency-box representation of the triangle and its exact strict-band margin. -/

open MeasureTheory
open scoped Interval

namespace Work2

noncomputable def wave (u x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * (u*x) : ℝ) * (Complex.I : ℂ))

private theorem mul_wave (u x v y : ℝ) :
    wave u x * wave v y = wave 1 (u*x + v*y) := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem sineKernel_eq_wave (x : ℝ) :
    (sineKernel x : ℂ) = ∫ u : ℝ in (-(1/2))..(1/2), wave u x := by
  rw [sineKernel_eq_intervalIntegral]
  apply congrArg (fun f : ℝ → ℂ => ∫ u : ℝ in (-(1/2))..(1/2), f u)
  funext u
  unfold wave
  apply congrArg Complex.exp
  push_cast
  ring

theorem realTriple_eq_bandIntegral (r : ℝ) (z : ℝ × ℝ) :
    (realTriple r z : ℂ) = ∫ a : ℝ in (-(1/2))..(1/2),
      ∫ b : ℝ in (-(1/2))..(1/2), ∫ c : ℝ in (-(1/2))..(1/2),
      wave 1 ((r*(a+c))*z.1 + (r*(b-c))*z.2) := by
  have he a b c : wave 1 ((r*(a+c))*z.1 + (r*(b-c))*z.2) =
      wave a (r*z.1) * (wave b (r*z.2) * wave c (r*(z.1-z.2))) := by
    rw [mul_wave, mul_wave]
    congr 1
    ring
  simp_rw [he, ← mul_assoc, intervalIntegral.integral_const_mul]
  unfold realTriple
  push_cast
  simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    ← sineKernel_eq_wave]
  rw [intervalIntegral.integral_mul_const, ← sineKernel_eq_wave]

theorem triple_box_frequency_bound {r a b c : ℝ} (hr : 0 ≤ r)
    (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) (hc : |c| ≤ 1/2) :
    |r*(a+c)| + |r*(b-c)| + |r*(a+c) + r*(b-c)| ≤ 2*r := by
  have hac : |a+c| ≤ 1 := (abs_add_le a c).trans (by linarith)
  have hbc : |b-c| ≤ 1 := (abs_sub _ _).trans (by linarith)
  have hab : |a+b| ≤ 1 := (abs_add_le a b).trans (by linarith)
  rw [triple_band_identity]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [show r*(a+c)+r*(b-c)=r*(a+b) by ring]
  simp only [abs_mul, abs_of_nonneg hr, max_le_iff]
  exact ⟨⟨by nlinarith [mul_nonneg hr (sub_nonneg.mpr hac)],
    by nlinarith [mul_nonneg hr (sub_nonneg.mpr hbc)]⟩,
    by nlinarith [mul_nonneg hr (sub_nonneg.mpr hab)]⟩

#print axioms Work2.realTriple_eq_bandIntegral
#print axioms Work2.triple_box_frequency_bound

end Work2
