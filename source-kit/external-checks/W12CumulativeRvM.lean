module

public import Zeta23.RvM.Statement
public import Zeta23.GammaFacts.Complete
public import W12CumulativeTransport

@[expose] public section

/-! Cumulative Riemann–von Mangoldt at arbitrary endpoint, including zero ordinates. -/
noncomputable section
open Set Filter MeasureTheory Complex
namespace Work2.Arithmetic.CountBridge
open Zeta23 Zeta23.RvM

theorem actual_cumulative_log_remainder :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ T : ℝ in atTop, |(Ncount 0 T:ℝ)-countMain T|≤K*Real.log T := by
  apply cumulative_log_remainder_of_contour gammaFacts exists_goodHeight backlund_horizontal vertical_two
  · intro B U hB hBU hgB hgU
    rw [N_eq_halfContour_completedZeta hB hBU hgB hgU,
      halfContour_completedZeta_split hB hBU hgB hgU,add_im,mul_add,
      gamma_side (zero_lt_one.trans_le hB) (zero_lt_one.trans (hB.trans_lt hBU)),add_sub_cancel_right]
  · exact mu_le_log gammaFacts
  · simpa only [zetaZeroConfig_N] using (riemannVonMangoldt gammaFacts).local_count

#print axioms actual_cumulative_log_remainder
end Work2.Arithmetic.CountBridge
