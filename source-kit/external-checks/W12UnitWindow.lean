module

public import W14ExplicitEndpoint

@[expose] public section

/-! Two-sided bound in the requested logarithmic convention. The interval
(t,t+1] counts analytic orders at all nontrivial zeros, before applying RH. -/
namespace Work2.Arithmetic.CountBridge

theorem actual_unit_window (t : ℝ) :
    (Zeta23.Ncount t (t+1) : ℝ) ≤ 1080000000 * Real.log (2 + |t|) := by
  have h := actual_strip_unit t
  rw [stripCount_eq_Ncount] at h
  have hx : |t| + 3 ≤ (2 + |t|)^2 := by nlinarith [abs_nonneg t, sq_nonneg |t|]
  have hi := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at hi
  norm_num at hi
  linarith

#print axioms actual_unit_window
end Work2.Arithmetic.CountBridge
