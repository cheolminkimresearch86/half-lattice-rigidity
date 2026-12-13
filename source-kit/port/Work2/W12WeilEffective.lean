module

public import Work2.W12WeilFrozen
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! A test-dependent computable height from a rational certificate for the
explicit seminorm budget. The logarithmic estimate itself has no unspecified
constant. This file treats the one-dimensional translated zero statistic. -/
noncomputable section
open MeasureTheory Set
open scoped FourierTransform
namespace Work2.Arithmetic.Weil.Native

theorem actual_weil_local_bound (rh : RiemannHypothesis) (g : SchwartzMap ℝ ℂ)
    {r a b T s : ℝ} (hr : 0≤r) (ha : 0<a) (hab : a<b)
    (hs : tsupport (𝓕 (g:ℝ→ℂ)) ⊆ Icc (-r) r) (hT : Real.exp 7≤T)
    (hw : s∈Icc (a*T) (b*T)) :
    ‖physicalZeroStatistic (CountBridge.actual_normalizedCounting rh) g s T-
       (∫ x,g x)-primeSeries T (𝓕 (g:ℝ→ℂ)) s‖
      ≤ explicitWeilConstant g r a b / Real.log T := by
  exact ((translated_formula_with_constant _ (actualRawTranslatedWeil rh)
    (fun g _ hb _ hl s => (translated_fullSigned_zeta_identity _ rh g hb hl s).1)
    g r a b hr ha hab hs).2 T hT s hw).2

/-- Arithmetic with rational numbers and natural exponents only. -/
def budgetExponent (c ε : ℚ) : ℕ := max 7 ⌈c/ε⌉₊

def budgetHeight (c ε : ℚ) : ℕ := 3 ^ budgetExponent c ε

private theorem log_height_budget {c ε : ℚ} {T : ℝ} (hε : 0<ε)
    (hT : (budgetHeight c ε:ℝ)≤T) :
    Real.exp 7≤T ∧ (c:ℝ)≤(ε:ℝ)*Real.log T := by
  let m := budgetExponent c ε
  have hmc : c/ε≤(m:ℚ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right 7 ⌈c/ε⌉₊))
  have hm7 : (7:ℝ)≤(m:ℝ) := by exact_mod_cast (le_max_left 7 ⌈c/ε⌉₊)
  have he : Real.exp (m:ℝ)≤T := by
    calc Real.exp (m:ℝ) = Real.exp 1^m := by rw [←Real.exp_nat_mul, mul_one]
         _ ≤ (3:ℝ)^m := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
         _ ≤ T := by simpa only [budgetHeight,Nat.cast_pow,Nat.cast_ofNat,m] using hT
  have hp := (Real.exp_pos _).trans_le he
  have hm := (Real.le_log_iff_exp_le hp).mpr he
  have hε' : 0<(ε:ℝ) := by exact_mod_cast hε
  have hc : (c:ℝ)/(ε:ℝ)≤m := by exact_mod_cast hmc
  exact ⟨(Real.exp_le_exp.mpr hm7).trans he,
    by have hh := (div_le_iff₀ hε').mp (hc.trans hm); linarith⟩

theorem actual_weil_error_le (rh : RiemannHypothesis) (g : SchwartzMap ℝ ℂ)
    {r a b T s : ℝ} {c ε : ℚ} (hr : 0≤r) (ha : 0<a) (hab : a<b)
    (hs : tsupport (𝓕 (g:ℝ→ℂ)) ⊆ Icc (-r) r) (hc : explicitWeilConstant g r a b ≤ c)
    (hε : 0<ε) (hT : (budgetHeight c ε:ℝ)≤T) (hw : s∈Icc (a*T) (b*T)) :
    ‖physicalZeroStatistic (CountBridge.actual_normalizedCounting rh) g s T-
       (∫ x,g x)-primeSeries T (𝓕 (g:ℝ→ℂ)) s‖ ≤ ε := by
  obtain ⟨ht,he⟩ := log_height_budget hε hT
  have hp : 0<Real.log T := Real.log_pos
    ((by linarith [Real.add_one_le_exp (7:ℝ)] : (1:ℝ)<Real.exp 7).trans_le ht)
  exact (actual_weil_local_bound rh g hr ha hab hs ht hw).trans ((div_le_iff₀ hp).mpr (hc.trans he))

/-- Any finite *supplied* list of one-dimensional tests with certified rational
budgets and tolerances has a single computable uniform height. -/
def finiteBudgetHeight {k : ℕ} (c ε : Fin k → ℚ) : ℕ :=
  Finset.univ.sup fun i => budgetHeight (c i) (ε i)

theorem finite_budget_apply {k : ℕ} (c ε : Fin k → ℚ) (i : Fin k) :
    budgetHeight (c i) (ε i) ≤ finiteBudgetHeight c ε :=
  Finset.le_sup (f := fun i => budgetHeight (c i) (ε i)) (Finset.mem_univ i)

#print axioms actual_weil_local_bound
#print axioms actual_weil_error_le
#print axioms finite_budget_apply
end Work2.Arithmetic.Weil.Native
