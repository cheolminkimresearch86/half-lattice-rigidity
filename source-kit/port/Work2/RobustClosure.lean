module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

/-! The numerical closing steps of Appendix A, separated from the probabilistic estimates. -/
namespace Work2.Quantitative

theorem two_inequalities {A p t : ℝ} (hp : p ≤ 20 / 9 * A + 6 * t)
    (ha : A ≤ 5 / 16 * p + 50 * t) : A ≤ 3735 / 22 * t := by
  linarith

theorem robust_closure {A p t D Ad : ℝ} (ht : 0 < t)
    (hp : p ≤ 20 / 9 * A + 6 * t) (ha : A ≤ 5 / 16 * p + 50 * t)
    (hD : D ≤ 30 * t) (hd : Ad ≤ A + D) :
    A < 170 * t ∧ Ad ≤ 200 * t := by
  have h := two_inequalities hp ha
  constructor <;> linarith

noncomputable def scale (M : ℝ) : ℝ := 10 ^ 6 * M ^ (-(1/4 : ℝ))

theorem scale_eq_manuscript {M : ℝ} (hM : 0 < M) :
    scale M = (((10 : ℝ)^24)⁻¹ * M) ^ (-(1/4 : ℝ)) := by
  rw [Real.mul_rpow (by positivity) hM.le, Real.inv_rpow (by positivity)]
  have hc : ((10:ℝ)^24) ^ (-(1/4:ℝ)) = ((10:ℝ)^6)⁻¹ := by
    rw [← Real.rpow_natCast (10:ℝ) 24, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg (show (0:ℝ) ≤ 10 by norm_num)]
  rw [hc, inv_inv]
  rfl

theorem scale_pos {M : ℝ} (hM : 0 < M) : 0 < scale M := by
  unfold scale
  positivity

theorem scale_fourth {M : ℝ} (hM : 0 < M) : (scale M)^4 * M = 10^24 := by
  rw [scale, mul_pow, ← Real.rpow_natCast (M ^ (-(1/4:ℝ))) 4,
    ← Real.rpow_mul hM.le]
  norm_num [Real.rpow_neg_one, hM.ne']

theorem scale_le_threshold {M : ℝ} (hM : 0 < M) :
    scale M ≤ 1/16 ↔ 16^4 * (10:ℝ)^24 ≤ M := by
  have hp := scale_pos hM
  have h := scale_fourth hM
  constructor
  · intro hs
    have h4 := pow_le_pow_left₀ hp.le hs 4
    have := mul_le_mul_of_nonneg_right h4 hM.le
    linarith
  · contrapose!
    intro hs
    have h4 := pow_lt_pow_left₀ hs (by norm_num) (by decide : 4 ≠ 0)
    have := mul_lt_mul_of_pos_right h4 hM
    linarith

theorem close_all_scales {M Ad : ℝ} (hM : 1 ≤ M)
    (hlarge : scale M ≤ 1/16 → Ad ≤ 200 * scale M)
    (hsmall : 16^4 * (10:ℝ)^24 > M → Ad ≤ 4) :
    Ad ≤ 2 * 10^8 * M ^ (-(1/4 : ℝ)) := by
  have hpos : 0 < M := by linarith
  have h : Ad ≤ 200 * scale M := by
    by_cases ht : scale M ≤ 1/16
    · exact hlarge ht
    · have := hsmall (lt_of_not_ge (fun hb => ht ((scale_le_threshold hpos).mpr hb)))
      linarith
  unfold scale at h
  linarith

end Work2.Quantitative
