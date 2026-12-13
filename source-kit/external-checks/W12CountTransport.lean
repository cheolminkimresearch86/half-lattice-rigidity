module

public import Zeta23.Statement
public import Work2.W12Count

@[expose] public section

/-! The count identity is independent of RH. RH enters only when the positive
critical-line labels are identified with all positive strip zeros. -/
noncomputable section
open Set
namespace Work2.Arithmetic.CountBridge

theorem stripCount_eq_Ncount (a b : ℝ) : stripCount a b=Zeta23.Ncount a b := by
  unfold stripCount Zeta23.Ncount
  apply finsum_mem_congr
  · ext z
    simp only [stripWindow,Zeta23.zerosIn,Zeta23.IsNontrivialZero,mem_setOf_eq,mem_Ioc,and_assoc]
  · intro z _
    rfl

theorem sourceCount_of_actual_rvm (hs : Zeta23.ZetaSeam)
    (h : Zeta23.RiemannVonMangoldt (Zeta23.zetaZeros hs)) : SourceCount := by
  constructor
  · simpa only [stripCount_eq_Ncount,Zeta23.zetaZeros_N,Zeta23.ell1,Zeta23.l] using h.main
  · simpa only [stripCount_eq_Ncount,Zeta23.zetaZeros_N] using h.local_count

#print axioms stripCount_eq_Ncount
#print axioms sourceCount_of_actual_rvm
end Work2.Arithmetic.CountBridge
