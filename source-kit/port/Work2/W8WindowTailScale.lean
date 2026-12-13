module

public import Work2.W8WindowTails

@[expose] public section

/-! The printed rational constant and exponent for both physical tails. -/
open MeasureTheory Set
noncomputable section
namespace Work2.QuantWindows

theorem window_tail_scaled {t L R : ℝ} (ht : 0<t) (ht₁ : t≤1) (hL : 0<L) (hR : R=16*L*t^(-(3/16:ℝ))) :
    let B := {s : ℝ | R/L < |s|}
    (∫ x in B, v x) ≤ (2*6^8/(7*16^7):ℝ)*t^(21/16:ℝ) ∧
      (∫ x in B, w x) < (2/1000:ℝ)*t^(21/16:ℝ) ∧
      (∫ x in B, v x) < (2/1000:ℝ)*t^(21/16:ℝ) := by
  have hr : R/L = 16*t^(-(3/16:ℝ)) := by rw [hR]; field_simp <;> ring
  have hp : 0<t^(3/16:ℝ) := Real.rpow_pos_of_pos ht _
  have h1 : 1≤t^(-(3/16:ℝ)) := by
    rw [Real.rpow_neg ht.le]
    exact (one_le_inv₀ hp).2 (Real.rpow_le_one ht.le ht₁ (by norm_num))
  have hval : (2*6^8/(7*(R/L)^7):ℝ) = (2*6^8/(7*16^7):ℝ)*t^(21/16:ℝ) := by
    rw [hr,mul_pow,← Real.rpow_natCast (t^(-(3/16:ℝ))) 7,←Real.rpow_mul ht.le,
      show (-(3/16:ℝ))*(7:ℕ)= -(21/16:ℝ) by norm_num,Real.rpow_neg ht.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos ht (21/16:ℝ))]
  have h := (window_tail (b:=R/L) (by rw [hr]; linarith)).trans_eq hval
  have hh := h.trans_lt (mul_lt_mul_of_pos_right (by norm_num : 2*6^8/(7*16^7:ℝ)<2/1000) (Real.rpow_pos_of_pos ht (21/16:ℝ)))
  exact ⟨h,w_tail_le_v.trans_lt hh,hh⟩

#print axioms window_tail_scaled
end Work2.QuantWindows
