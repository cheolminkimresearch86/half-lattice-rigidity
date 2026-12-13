module

public import SelectedAnalysis.OriginalStatement

public section

/-- The conductor-one specialization required for the Riemann zeta function
is ruled out by the type of B's analytic family. -/
theorem W11Audit.no_conductor_one_family {J : ℕ}
    (d : SelectedEnergy.Analytic.Family 1 J) : False :=
  (lt_irrefl 1) d.conductor_gt_one

/-- The same obstruction at the character level, independently of the modulus. -/
theorem W11Audit.no_principal_component {q J : ℕ} [NeZero q]
    (d : SelectedEnergy.Analytic.Family q J) (j : Fin J) :
    d.χ j ≠ 1 := d.nonprincipal j

#print axioms W11Audit.no_conductor_one_family
#print axioms W11Audit.no_principal_component
