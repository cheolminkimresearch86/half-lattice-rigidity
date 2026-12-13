module

public import Work2.PrimeSeparation
public import Work2.EffectiveBounds
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

@[expose] public section

/-! Appendix B.1: the physical height integral of a prime-product phase.
No asymptotic formula about zeta zeros is needed for the off-diagonal estimate. -/
noncomputable section
open MeasureTheory Set
open scoped FourierTransform BigOperators ContDiff
namespace Work2.Arithmetic

/-- Physical, normalized average for a single product phase. -/
def heightWave (h : ℝ → ℂ) (T l : ℝ) : ℂ :=
  (T : ℂ)⁻¹ * ∫ s : ℝ, Complex.exp ((-(s*l) : ℝ) * Complex.I) * h (s/T)

theorem heightWave_fourier (h : ℝ → ℂ) {T : ℝ} (hT : 0<T) (l : ℝ) :
    heightWave h T l = 𝓕 h (T*l/(2*Real.pi)) := by
  let f (x : ℝ) := Complex.exp ((-2*Real.pi*x*(T*l/(2*Real.pi)) : ℝ)*Complex.I) * h x
  have he (s : ℝ) : Complex.exp ((-(s*l):ℝ)*Complex.I)*h (s/T) = f (s/T) := by
    dsimp only [f]
    congr 3
    push_cast
    field_simp [hT.ne',Real.pi_ne_zero] <;> ring
  simp_rw [heightWave,he,Measure.integral_comp_div f T,abs_of_pos hT,Complex.real_smul,
    ←mul_assoc,inv_mul_cancel₀ (show (T:ℂ)≠0 by exact_mod_cast hT.ne'),one_mul]
  rw [Real.fourier_real_eq_integral_exp_smul]
  rfl

theorem heightWave_derivative_bound {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    {T : ℝ} (hT : 0<T) (l : ℝ) (j : ℕ) :
    |T*l|^j * ‖heightWave h T l‖ ≤ ∫ x : ℝ, ‖iteratedDeriv j h x‖ := by
  have hcd (n : ℕ) : HasCompactSupport (iteratedDeriv n h) := by
    induction n with
    | zero => simpa using hc
    | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv
  have hd (n : ℕ) (_ : (n:ℕ∞)≤⊤) : Integrable (iteratedDeriv n h) :=
    (hh.continuous_iteratedDeriv n (by exact_mod_cast (le_top : (n:ℕ∞)≤⊤))).integrable_of_hasCompactSupport (hcd n)
  let x := T*l/(2*Real.pi)
  have he := congrFun (Real.fourier_iteratedDeriv (N:=⊤) (n:=j) hh hd (by simp)) x
  have hnorm : ‖(2*Real.pi*Complex.I*(x:ℂ))‖ = |T*l| := by
    simp only [norm_mul,Complex.norm_real,Complex.norm_I,Real.norm_eq_abs,mul_one,
      Complex.norm_ofNat,abs_of_pos Real.pi_pos]
    dsimp [x]
    rw [abs_div,abs_of_pos (by positivity : 0<2*Real.pi)]
    field_simp
  rw [heightWave_fourier h hT,←hnorm,←norm_pow,←norm_smul,←he,Real.fourier_real_eq_integral_exp_smul]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1
  funext u
  simp [norm_smul,Complex.norm_exp]

theorem heightWave_product_bound {h : ℝ→ℂ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    {T R : ℝ} {U V : ℕ} (hT : 0<T) (hR : 0<R) (hU : 0<U) (hV : 0<V)
    (hne : U≠V) (hprod : (U:ℝ)*V≤R^2) (j : ℕ) :
    ‖heightWave h T (Real.log ((U:ℝ)/V))‖ ≤
      (2*R/T)^j * ∫ x : ℝ, ‖iteratedDeriv j h x‖ := by
  let l := Real.log ((U:ℝ)/V)
  have hg : 1/(2*R)≤|l| := off_diagonal_gap hU hV hne hprod hR
  have hphase : 1≤(2*R/T)*|T*l| := by
    rw [abs_mul,abs_of_pos hT]
    have Q := (div_le_iff₀ (show 0<2*R by positivity)).mp hg
    convert Q using 1
    field_simp <;> ring
  have H := mul_le_mul_of_nonneg_left (heightWave_derivative_bound hh hc hT l j)
    (by positivity : 0≤(2*R/T)^j)
  rw [←mul_assoc,←mul_pow] at H
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hphase)).trans H

theorem sum_inv_sqrt (N : ℕ) : ∑ i : Fin N, (Real.sqrt ((i.val:ℝ)+1))⁻¹ ≤ 2*Real.sqrt N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc,Fin.val_last,Nat.cast_succ]
    have ha := Real.sq_sqrt (show 0≤(n:ℝ) by positivity)
    have hb := Real.sq_sqrt (show 0≤(n:ℝ)+1 by positivity)
    have hp : 0<Real.sqrt ((n:ℝ)+1) := by positivity
    have hd : (Real.sqrt ((n:ℝ)+1))⁻¹ ≤ 2*(Real.sqrt ((n:ℝ)+1)-Real.sqrt n) := by
      rw [←one_div,div_le_iff₀ hp]
      nlinarith [sq_nonneg (Real.sqrt ((n:ℝ)+1)-Real.sqrt n)]
    linarith

#print axioms heightWave_derivative_bound
#print axioms heightWave_product_bound
#print axioms sum_inv_sqrt
end Work2.Arithmetic
