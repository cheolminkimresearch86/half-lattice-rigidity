module

public import Work2.W8ExactEvent
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! Evaluation of the manuscript's complex phase window at zero and one. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Work2.W8
open Windows

def phaseWindow (m : ℕ) (α : ℝ) (N : ℤ → ℕ) : ℂ :=
  (∑ j ∈ Finset.range (2*m), (N (j:ℤ):ℂ) * Complex.exp ((j:ℂ) * (Real.pi * Complex.I) * (α:ℂ))) / (m:ℂ)

theorem phaseWindow_zero (m : ℕ) (N : ℤ → ℕ) : phaseWindow m 0 N = (zZero m N:ℂ) := by
  simp [phaseWindow,zZero,centeredWindow]

theorem phaseWindow_one (m : ℕ) (N : ℤ → ℕ) : phaseWindow m 1 N = (zOne m N:ℂ) := by
  simp [phaseWindow,zOne,centeredWindow, Complex.exp_nat_mul, Complex.exp_pi_mul_I, mul_comm ((N _:ℕ):ℂ)]

theorem phase_means {Q : Measure (ℤ → ℕ)} (hI : ∀ i : ℕ, Integrable (fun N : ℤ → ℕ => (N (i:ℤ):ℝ)) Q)
    (hmean : ∀ i : ℕ, (∫ N : ℤ → ℕ, (N (i:ℤ):ℝ) ∂Q) = 1/2) (m : ℕ) (hm : m ≠ 0) :
    (∫ N, phaseWindow m 0 N ∂Q) = 1 ∧ (∫ N, phaseWindow m 1 N ∂Q) = 0 := by
  have hn : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  constructor
  · simp only [phaseWindow_zero, integral_complex_ofReal, Complex.ofReal_eq_one]
    unfold zZero centeredWindow
    rw [integral_div, integral_finsetSum _ (fun i _ => hI i)]
    simp [hmean,nsmul_eq_mul,hn]
    field_simp
  · simp only [phaseWindow_one, integral_complex_ofReal, Complex.ofReal_eq_zero]
    unfold zOne centeredWindow
    rw [integral_div, integral_finsetSum _ (fun i _ => (hI i).const_mul ((-1:ℝ)^i))]
    simp_rw [integral_const_mul, hmean, ←Finset.sum_mul, sum_even_alternating, zero_mul,zero_div]

#print axioms phaseWindow_one
#print axioms phase_means
end Work2.W8
