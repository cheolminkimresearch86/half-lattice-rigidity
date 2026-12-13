module

public import W12ActualSignedCells
public import Zeta23.WeilEF.Effective
public import Work2.W9EndpointThreshold
public import Work2.W9SharpUniform

meta import W12ActualSignedCells
meta import Zeta23.WeilEF.Effective
meta import Work2.W9EndpointThreshold
meta import Work2.W9SharpUniform

@[expose] public section

/-! A numerical signed-cell constant and an executable endpoint cutoff.
The prefix estimate absorbs the exceptional small heights in the unfolding.
All labels and both signs are those of the original W9 finite comparison. -/
open Set
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W10

theorem actual_strip_unit (t : ℝ) :
    (stripCount t (t+1) : ℝ) ≤ 540000000 * Real.log (|t|+3) := by
  rw [stripCount_eq_Ncount]
  exact Zeta23.WeilEF.zeta_local_zero_count_explicit t

theorem prefix_below_five (rh : RiemannHypothesis) (h : normalizedCounting)
    {d : ℝ} (hd : d ≤ 5) :
    ((ordinates h).prefixSites d).card ≤ 2400000000000 := by
  have hl : 1 ≤ Real.log 64 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<64)]
    linarith [Real.exp_one_lt_d9]
  have hp : 5 ≤ phi 64 := (le_div_iff₀ (by positivity)).mpr (by linarith [Real.pi_lt_four])
  have hs : (ordinates h).prefixSites d ⊆ (ordinates h).prefixSites (phi 64) :=
    fun i hi => ((ordinates h).mem_prefix _ _).mpr
      (((ordinates h).mem_prefix _ _).mp hi |>.trans (hd.trans hp))
  refine (Finset.card_le_card hs).trans ?_
  have he := Fintype.card_congr (prefixEquiv h (phi 64))
  rw [Fintype.card_coe,base_card_as_strip rh (by norm_num : (1:ℝ)≤64)] at he
  rw [he]
  have hc := count_padded rh (by norm_num) actual_strip_unit (by norm_num : (0:ℝ)≤1)
    64 (by norm_num : (64:ℝ)≤1+(64:ℕ))
  norm_num at hc
  have hb : (stripCount 1 64:ℝ) ≤ 2400000000000 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<68)]
  exact_mod_cast hb

/-- Rational arithmetic constant for both signs and the closed interval. -/
def signedCellBoundQ : ℚ := 6000000000000

theorem explicit_signed_cells (rh : RiemannHypothesis) (u : ℝ) :
    (((ordinates (actual_normalizedCounting rh)).signedClosed u (u+1)).card:ℝ) ≤
      (signedCellBoundQ:ℝ) * (1 + Real.log (2+|u|)) := by
  let h := actual_normalizedCounting rh
  have hd : |phi (Real.exp 1)|+3+1 ≤ 5 := by
    rw [phi,Real.log_exp,mul_one,abs_of_pos (by positivity : 0<Real.exp 1/(2*Real.pi))]
    have he : Real.exp 1/(2*Real.pi) ≤ 1 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith [Real.exp_one_lt_d9,Real.pi_gt_three])
    linarith
  have hp := Nat.cast_le (α:=ℝ) |>.mpr (prefix_below_five rh h hd)
  have hC : signedCellConstant h 540000000 ≤ (signedCellBoundQ:ℝ) := by
    unfold signedCellConstant signedCellBoundQ
    push_cast at hp ⊢
    linarith
  have hl := Real.log_nonneg (show 1≤2+|u| by linarith [abs_nonneg u])
  exact (signedCell_fixed rh h (by norm_num) actual_strip_unit u).trans
    (mul_le_mul_of_nonneg_right hC (by linarith))

def actualEndpointCutoff (M ε : ℚ) : ℕ := endpointCutoffQ signedCellBoundQ M ε

theorem actual_endpoint_cutoff_spec (rh : RiemannHypothesis) (M ε : ℚ)
    (hM : 0≤M) (he : 0<ε) {V : ℝ} (hV : (actualEndpointCutoff M ε:ℝ)≤V)
    (s : Set ℝ) (hs : MeasurableSet s) (hgap : ∀ x∈s,|x|≤M) :
    |periodicIntensity V s-((ordinates (actual_normalizedCounting rh)).trueCount V M s:ℝ)/V| ≤ ε :=
  endpoint_cutoff_spec (actual_normalizedCounting rh) signedCellBoundQ M ε
    (by norm_num [signedCellBoundQ]) hM he (explicit_signed_cells rh) hV s hs hgap

theorem actual_uniform_sharp_endpoint (rh : RiemannHypothesis) {M V : ℝ}
    (hM : 0≤M) (hV : 2*M<V) (s : Set ℝ) (hs : MeasurableSet s) (hgap : ∀ x∈s, |x|≤M) :
    |periodicIntensity V s-((ordinates (actual_normalizedCounting rh)).trueCount V M s:ℝ)/V| ≤
      (192*(signedCellBoundQ:ℝ)^2)*(1+M)^2*Real.log (2+V+M)^2/V :=
  uniform_sharp_endpoint _ (by norm_num [signedCellBoundQ]) (explicit_signed_cells rh)
    hM hV s hs hgap

#eval actualEndpointCutoff 1 (1/10)
#print axioms actual_strip_unit
#print axioms prefix_below_five
#print axioms explicit_signed_cells
#print axioms actual_endpoint_cutoff_spec
#print axioms actual_uniform_sharp_endpoint
end Work2.Arithmetic.CountBridge
