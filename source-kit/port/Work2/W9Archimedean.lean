module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Uniform archimedean convolution estimates in Appendix B. The logarithmic
part is unconditional. The extension to a gamma factor explicitly displays
the uniform digamma estimate it uses. -/
noncomputable section
open MeasureTheory
namespace Work2.Arithmetic

theorem height_log_envelope {T a b s α : ℝ} (hT : 1≤T) (ha : 0<a) (hα : 1≤α)
    (hs : a*T≤s) (hs' : s≤b*T) (x : ℝ) :
    |Real.log (2+|s+x/α|)-Real.log T| ≤ (2+b+1/a)*(1+|x|) := by
  let Y := 2+|s+x/α|
  have hp : 0<T := by linarith
  have hp' : 0<α := by linarith
  have hy : 2≤Y := by dsimp [Y];linarith [abs_nonneg (s+x/α)]
  have hys : 0<Y := by linarith
  have hsp : 0≤s := (mul_pos ha hp).le.trans hs
  have hbp : 0≤b := nonneg_of_mul_nonneg_left (hsp.trans hs') hp
  have hx : |x/α| ≤ |x| := by
    rw [abs_div,abs_of_pos hp']
    exact div_le_self (abs_nonneg _) hα
  have upper : Y≤(2+b+|x|)*T := by
    have H := abs_add_le s (x/α)
    rw [abs_of_nonneg hsp] at H
    dsimp [Y]
    nlinarith [mul_le_mul_of_nonneg_left hT (abs_nonneg x)]
  have lower : a*T≤Y+|x| := by
    have H := abs_sub (s+x/α) (x/α)
    rw [add_sub_cancel_right,abs_of_nonneg hsp] at H
    dsimp [Y];linarith
  have hA : Real.log Y-Real.log T≤2+b+|x| := by
    rw [←Real.log_div hys.ne' hp.ne']
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans ((by linarith [(div_le_iff₀ hp).mpr upper]))
  have hB : Real.log T-Real.log Y ≤ (1/a)*(1+|x|) := by
    rw [←Real.log_div hp.ne' hys.ne']
    have hh : T / Y ≤ (1/a)*(1+|x|) := by
      rw [div_le_iff₀ hys]
      field_simp [ha.ne']
      nlinarith only [lower,mul_le_mul_of_nonneg_right hy (abs_nonneg x),abs_nonneg x]
    linarith [Real.log_le_sub_one_of_pos (div_pos hp hys)]
  apply abs_le.mpr
  constructor
  · dsimp [Y] at hB
    nlinarith [mul_nonneg hbp (abs_nonneg x),abs_nonneg x]
  · dsimp [Y] at hA
    nlinarith [mul_nonneg hbp (abs_nonneg x),mul_nonneg (one_div_nonneg.mpr ha.le) (by positivity : 0≤1+|x|),abs_nonneg x]

def archimedeanTerm (g : ℝ→ℂ) (Ω : ℝ→ℝ) (T s α : ℝ) : ℂ :=
  ((Real.log T:ℂ)⁻¹)*(∫ x : ℝ, g x*(Ω (s+x/α):ℂ))

/-- A uniform pointwise error for the special function is converted into an
explicit O(1/log T) convolution error with a finite first Schwartz moment. -/
theorem archimedean_comparison (g : SchwartzMap ℝ ℂ) (Ω : ℝ→ℝ) (hΩ : Measurable Ω)
    {C : ℝ} (hC : 0≤C) (herr : ∀ y, |Ω y-Real.log (2+|y|)|≤C)
    {T a b s α : ℝ} (hT : 1<T) (ha : 0<a) (hα : 1≤α) (hs : a*T≤s) (hs' : s≤b*T) :
    ‖archimedeanTerm g Ω T s α-∫ x : ℝ,g x‖ ≤
      ((C+2+b+1/a)*(∫ x : ℝ, (1+|x|)*‖g x‖))/Real.log T := by
  have hp := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have hbp : 0≤b := nonneg_of_mul_nonneg_left ((mul_pos ha hp).le.trans (hs.trans hs')) hp
  let K := C+2+b+1/a
  have hK : 0≤K := by dsimp [K];positivity
  let f := fun x : ℝ => g x*((Ω (s+x/α)-Real.log T:ℝ):ℂ)
  have hPt (x : ℝ) : |Ω (s+x/α)-Real.log T|≤K*(1+|x|) := by
    have H := abs_sub_le (Ω (s+x/α)) (Real.log (2+|s+x/α|)) (Real.log T)
    have J := height_log_envelope hT.le ha hα hs hs' x
    dsimp [K];nlinarith [herr (s+x/α),mul_nonneg hC (abs_nonneg x)]
  have hbnd (x : ℝ) : ‖f x‖≤K*((1+|x|)*‖g x‖) := by
    dsimp [f];rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    nlinarith only [mul_le_mul_of_nonneg_left (hPt x) (norm_nonneg (g x))]
  have hm : Integrable (fun x:ℝ => (1+|x|)*‖g x‖) := by
    have hi := g.integrable_pow_mul volume 1
    simpa only [one_add_mul,one_mul,Pi.add_def,Real.norm_eq_abs,pow_one] using g.integrable.norm.add hi
  have hf : Integrable f := (hm.const_mul K).mono' (by
    dsimp [f];exact (g.continuous.measurable.mul ((Complex.measurable_ofReal.comp
      ((hΩ.comp (measurable_const.add (measurable_id.div_const _))).sub measurable_const)))).aestronglyMeasurable)
    (ae_of_all _ hbnd)
  have hsplit (x : ℝ) : g x*(Ω (s+x/α):ℂ) = f x+g x*(Real.log T:ℂ) := by dsimp [f];push_cast;ring
  have e : archimedeanTerm g Ω T s α-∫ x : ℝ,g x = ((Real.log T:ℂ)⁻¹)*(∫ x : ℝ,f x) := by
    simp_rw [archimedeanTerm,hsplit,integral_add hf (g.integrable.mul_const _),integral_mul_const]
    field_simp [show (Real.log T:ℂ)≠0 by exact_mod_cast hl.ne'] <;> ring
  rw [e,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hl.le,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hl.le)
  rw [←integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hf.norm (hm.const_mul K) hbnd)

theorem archimedean_log_convolution (g : SchwartzMap ℝ ℂ) {T a b s α : ℝ}
    (hT : 1<T) (ha : 0<a) (hα : 1≤α) (hs : a*T≤s) (hs' : s≤b*T) :
    ‖archimedeanTerm g (fun y=>Real.log (2+|y|)) T s α-∫ x : ℝ,g x‖ ≤
      ((2+b+1/a)*(∫ x : ℝ, (1+|x|)*‖g x‖))/Real.log T := by
  simpa only [zero_add] using archimedean_comparison g (fun y=>Real.log (2+|y|))
    (by fun_prop) (C:=0) (by norm_num) (by simp) hT ha hα hs hs'

#print axioms archimedean_comparison
#print axioms archimedean_log_convolution
end Work2.Arithmetic
