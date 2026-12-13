module

public import Zeta.EulerMaclaurin.Continuation

@[expose] public section

/-! Nonvanishing of the midpoint follows from the strict real-strip sign theorem. -/
namespace Work2.Arithmetic.Weil

theorem central_nonzero : riemannZeta (1/2:ℂ) ≠ 0 := by
  have hn := riemannZeta_ofReal_re_neg_of_mem_Ioo (x:=1/2) (by constructor <;> norm_num)
  intro hz
  norm_num at hn
  rw [hz] at hn
  exact lt_irrefl _ hn

#print axioms riemannZeta_ofReal_re_neg_of_mem_Ioo
#print axioms central_nonzero
end Work2.Arithmetic.Weil
