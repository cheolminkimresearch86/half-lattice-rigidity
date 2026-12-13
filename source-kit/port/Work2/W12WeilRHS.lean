module

public import Work2.W12WeilKernel
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section

/-! The external theorem is applied at the true zero configuration.
Real zero coordinates use RH. The right side keeps both pole evaluations
and both signed von Mangoldt terms. -/
noncomputable section
open Set MeasureTheory
open scoped FourierTransform ContDiff
namespace Work2.Arithmetic.Weil.Native

def extension (G : ℝ→ℂ) (l s : ℝ) (z : ℂ) : ℂ :=
  ∫ ξ : ℝ, Complex.exp ((l:ℂ)*Complex.I*(z-s)*ξ)*G ξ

theorem transform_kernel_real (g : SchwartzMap ℝ ℂ) {l : ℝ} (hl : 0<l) (s x : ℝ) :
    literatureTransform (kernel (𝓕 (g:ℝ→ℂ)) l s) x = g ((l/(2*Real.pi))*(x-s)) := by
  let r := (l/(2*Real.pi))*(x-s)
  have H := congrFun (g.continuous.fourierInv_fourier_eq g.integrable (𝓕 g).integrable) r
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at H
  change literatureTransform _ x=_
  rw [transform_kernel _ hl]
  refine Eq.trans ?_ H
  congr 1;funext u
  rw [smul_eq_mul]
  congr 2
  dsimp [r];push_cast;field_simp [Real.pi_ne_zero] <;> ring

theorem transform_external_arch (g : SchwartzMap ℝ ℂ) (bracket : ℝ→ℝ) {l : ℝ} (hl : 0<l) (s : ℝ) :
    (1/(2*Real.pi):ℂ)*(∫ r : ℝ,literatureTransform (kernel (𝓕 (g:ℝ→ℂ)) l s) r*
      (bracket r:ℂ)) =
      (l:ℂ)⁻¹ * ∫ x : ℝ,g x*(bracket (s+x/(l/(2*Real.pi))):ℂ) := by
  let α := l/(2*Real.pi)
  let F := fun x : ℝ => g x*(bracket (s+x/α):ℂ)
  have ha : 0<α := by dsimp [α];positivity
  have he (r : ℝ) : literatureTransform (kernel (𝓕 (g:ℝ→ℂ)) l s) r*(bracket r:ℂ) =
      (fun t => F (α*t)) (r+(-s)) := by
    rw [transform_kernel_real _ hl]
    dsimp only [F];rw [←sub_eq_add_neg,mul_div_cancel_left₀ _ ha.ne',add_sub_cancel]
  simp_rw [he,integral_add_right_eq_self (fun t => F (α*t)) (-s),
    Measure.integral_comp_mul_left F α,abs_of_pos (inv_pos.mpr ha),Complex.real_smul]
  change 1/(2*Real.pi:ℂ)*((α⁻¹:ℝ)*(∫ x,F x))=(l:ℂ)⁻¹*(∫ x,F x)
  rw [←mul_assoc]
  congr 1
  dsimp only [α];push_cast;field_simp [Real.pi_ne_zero,hl.ne']

/-- Printed local prime series, with both signs of frequency and with the
von Mangoldt minus sign. The missing m=0 term is identically zero. -/
def signedPrimes (G : ℝ→ℂ) (l s : ℝ) : ℂ :=
  ∑' n : ℕ, ∑ e : Bool,
    let m := n+1
    let u := if e then Real.log m else -Real.log m;
    -((ArithmeticFunction.vonMangoldt m/Real.sqrt m/l:ℝ):ℂ)*
      G (u/l)*Complex.exp (((-(s*u):ℝ):ℂ)*Complex.I)

theorem translated_prime_terms (G : ℝ→ℂ) (l s : ℝ) :
    -(∑' m : ℕ, ((ArithmeticFunction.vonMangoldt m/Real.sqrt m:ℝ):ℂ)*
        (kernel G l s (Real.log m)+kernel G l s (-Real.log m))) = signedPrimes G l s := by
  let f (m : ℕ) : ℂ := ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ):ℂ)*
    (kernel G l s (Real.log m)+kernel G l s (-Real.log m))
  have hshift : ∑' m,f m = ∑' n,f (n+1) := by
    by_cases hs : Summable f
    · simpa only [show f 0=0 by simp [f],zero_add] using hs.tsum_eq_zero_add
    · rw [tsum_eq_zero_of_not_summable hs,tsum_eq_zero_of_not_summable]
      exact fun h => hs ((summable_nat_add_iff 1).mp h)
  change -(∑' m,f m)=_
  rw [hshift,←tsum_neg,signedPrimes]
  apply tsum_congr
  intro n
  rw [Fintype.sum_bool]
  dsimp only [f,kernel]
  simp only [ite_true,ite_false,Bool.false_eq_true]
  push_cast
  ring

/-- Expand analytic multiplicity to separate occurrences at one height.
Absolute convergence of the expanded series follows from the external zero sum. -/
theorem labelled_zero_sum {Z : Type*} (m : Z → ℕ) (H : Z → ℂ)
    (hs : Summable fun z => (m z : ℂ)*H z) :
    Summable (fun p : Σ z : Z, Fin (m z) => H p.1) ∧
    (∑' p : Σ z : Z, Fin (m z), H p.1) = ∑' z, (m z : ℂ)*H z := by
  have ha : Summable (fun p : Σ z : Z, Fin (m z) => H p.1) := by
    apply Summable.of_norm
    apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, norm_mul, Complex.norm_natCast] using hs.norm
  refine ⟨ha, ha.tsum_sigma.trans ?_⟩
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]

#print axioms labelled_zero_sum
#print axioms translated_prime_terms
#print axioms transform_kernel_real
#print axioms transform_external_arch
end Work2.Arithmetic.Weil.Native
