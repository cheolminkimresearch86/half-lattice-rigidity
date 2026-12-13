module

public import W14ExplicitPeriod

@[expose] public section

/-! Explicit pointwise scaled cell counts. All signs, low labels, analytic
multiplicities and both possible physical endpoints are included by
the physical closed cell bound. No independence or averaging is used. -/
open Set
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W10

theorem physicalCellConstant_numeric (rh : RiemannHypothesis) :
    physicalCellConstant 540000000 ≤ 200000000000 := by
  have hc := count_padded rh (by norm_num) actual_strip_unit (by norm_num : (0:ℝ)≤1)
    10 (T:=10) (by norm_num)
  norm_num at hc
  have hb : (stripCount 1 10:ℝ) ≤ 80000000000 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<14)]
  have hl : (Fintype.card LowLabel:ℝ) ≤ 2000000000 := by exact_mod_cast actual_low_card rh
  rw [physicalCellConstant,base_card_as_strip rh (by norm_num : (1:ℝ)≤10)]
  linarith

theorem explicit_closed_physical (rh : RiemannHypothesis) (u : ℝ) :
    ((physicalClosedCell (actual_normalizedCounting rh) u).card:ℝ) ≤
      200000000000*(1+Real.log (2+|u|)) := by
  have hl := Real.log_nonneg (show 1≤2+|u| by linarith [abs_nonneg u])
  exact (physicalCell_fixed rh _ (by norm_num) actual_strip_unit u).trans
    (mul_le_mul_of_nonneg_right (physicalCellConstant_numeric rh) (by linarith))

theorem explicit_scaled_cells_log (rh : RiemannHypothesis) {a T s : ℝ} (ha : 1≤a)
    (ht : 1≤T) (hs : s∈Ioc (T/2) (3*T)) (j : ℤ) :
    ((scaledPhysicalCell (actual_normalizedCounting rh) a s j).card:ℝ) ≤
      200000000000*(1+Real.log (2+3*T+|(j:ℝ)|)) := by
  let u := s+(j:ℝ)/a
  have hu : |u|≤3*T+|(j:ℝ)| := by
    have h := abs_add_le s ((j:ℝ)/a)
    rw [abs_of_nonneg (by linarith [hs.1] : 0≤s),abs_div,abs_of_pos (zero_lt_one.trans_le ha)] at h
    exact h.trans (add_le_add hs.2 (div_le_self (abs_nonneg _) ha))
  have hcard : ((scaledPhysicalCell (actual_normalizedCounting rh) a s j).card:ℝ) ≤
      ((physicalClosedCell (actual_normalizedCounting rh) u).card:ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  exact hcard.trans ((explicit_closed_physical rh u).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right
      (Real.log_le_log (by positivity) (by linarith : 2+|u|≤2+3*T+|(j:ℝ)|)) 1) (by norm_num)))

theorem explicit_scaled_cells (rh : RiemannHypothesis) {a T s : ℝ} (ha : 1≤a)
    (ht : 1≤T) (hs : s∈Ioc (T/2) (3*T)) (j : ℤ) :
    ((scaledPhysicalCell (actual_normalizedCounting rh) a s j).card:ℝ) ≤
      10000000000000*(Real.log T + 1 + |(j:ℝ)|) := by
  refine (explicit_scaled_cells_log rh ha ht hs j).trans ?_
  have hp := zero_lt_one.trans_le ht
  have h := Real.log_le_log (show 0<2+3*T+|(j:ℝ)| by positivity)
    (show 2+3*T+|(j:ℝ)|≤T*(5+|(j:ℝ)|) by
      nlinarith [mul_le_mul_of_nonneg_right ht (abs_nonneg (j:ℝ))])
  rw [Real.log_mul hp.ne' (by positivity)] at h
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0<5+|(j:ℝ)|),
    Real.log_nonneg ht,abs_nonneg (j:ℝ)]

theorem explicit_scaled_cells_near (rh : RiemannHypothesis) {a T s : ℝ} (ha : 1≤a)
    (ht : 1≤T) (hs : s∈Ioc (T/2) (3*T)) (j : ℤ) (hl : 1≤Real.log T) (hj : |(j:ℝ)|≤T) :
    ((scaledPhysicalCell (actual_normalizedCounting rh) a s j).card:ℝ) ≤
      10000000000000*Real.log T := by
  refine (explicit_scaled_cells_log rh ha ht hs j).trans ?_
  have hp := zero_lt_one.trans_le ht
  have h := Real.log_le_log (show 0<2+3*T+|(j:ℝ)| by positivity)
    (show 2+3*T+|(j:ℝ)|≤6*T by linarith)
  rw [Real.log_mul (by norm_num) hp.ne'] at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]

theorem explicit_scaled_cells_far (rh : RiemannHypothesis) {a T s : ℝ} (ha : 1≤a)
    (ht : 1≤T) (hs : s∈Ioc (T/2) (3*T)) (j : ℤ) (hj : T≤|(j:ℝ)|) :
    ((scaledPhysicalCell (actual_normalizedCounting rh) a s j).card:ℝ) ≤
      10000000000000*(1+|(j:ℝ)|) := by
  refine (explicit_scaled_cells_log rh ha ht hs j).trans ?_
  have hp := zero_lt_one.trans_le ht
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0<2+3*T+|(j:ℝ)|)]

#check explicit_scaled_cells
#check explicit_scaled_cells_near
#check explicit_scaled_cells_far
#print axioms physicalCellConstant_numeric
#print axioms explicit_closed_physical
#print axioms explicit_scaled_cells_log
#print axioms explicit_scaled_cells
#print axioms explicit_scaled_cells_near
#print axioms explicit_scaled_cells_far
end Work2.Arithmetic.CountBridge
