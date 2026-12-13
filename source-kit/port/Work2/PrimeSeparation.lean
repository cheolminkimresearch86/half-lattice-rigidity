module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.Tactic

@[expose] public section

/-! The spacing estimate for unequal diagonal products in Appendix B.1. -/
namespace Work2.Arithmetic

private theorem log_ratio_lower {u v : ℕ} {R : ℝ} (hu : 0 < u)
    (huv : u < v) (hR : (u:ℝ) * v ≤ R^2) (hr : 0 < R) :
    1 / (2*R) ≤ Real.log ((v:ℝ)/u) := by
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hv' : (u:ℝ) + 1 ≤ v := by exact_mod_cast huv
  have huR : (u:ℝ) ≤ R := by
    nlinarith [mul_nonneg (show 0 ≤ (u:ℝ) by positivity) (show (0:ℝ) ≤ (v:ℝ)-u by linarith)]
  have h1 : 1/(2*R) ≤ 1/((u:ℝ)+1) := by
    apply one_div_le_one_div_of_le (by positivity); linarith
  have h2 := Real.one_sub_inv_le_log_of_pos (x:=((u:ℝ)+1)/u) (by positivity)
  have he : (1:ℝ)-(((u:ℝ)+1)/u)⁻¹ = 1/((u:ℝ)+1) := by
    field_simp <;> ring
  rw [he] at h2
  exact h1.trans (h2.trans (Real.log_le_log (by positivity) (by gcongr)))

theorem off_diagonal_gap {U V : ℕ} {R : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hne : U ≠ V) (hprod : (U:ℝ)*V ≤ R^2) (hr : 0 < R) :
    1 / (2*R) ≤ |Real.log ((U:ℝ)/V)| := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hh := log_ratio_lower hU h hprod hr
    rw [Real.log_div (by positivity) (by positivity)] at hh ⊢
    exact hh.trans (by simpa only [neg_sub] using (neg_le_abs (Real.log U - Real.log V)))
  · exact (log_ratio_lower hV h (by simpa [mul_comm] using hprod) hr).trans (le_abs_self _)

end Work2.Arithmetic
