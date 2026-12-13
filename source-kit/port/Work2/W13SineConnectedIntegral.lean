module
public import Work2.W13SineConnected
public import Work2.W13SineSplitPair
public import Work2.W13SineTracePeak
@[expose] public section
/-! Strict-band connected sine multiplier as an alternating sum of actual
interval overlaps. The labels are the original test indices. -/
noncomputable section
open Finset Classical MeasureTheory
namespace Work2.Arithmetic
local instance instSetoidIntegral (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _
local instance instQuotientIntegral {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _
variable {A : Type*} [Fintype A]

def sineWalkIntegral (x : A → ℝ) (p : List A) : ℂ :=
  ∫ z : ℝ, ∏ i : Fin p.length, sineBandIndicator (z + ((p.take (i.val+1)).map x).sum)

def sineOrderIntegral (x : A → ℝ) : ℂ :=
  (∑ p ∈ labelOrders univ, sineWalkIntegral x p) *
      (-1:ℂ)^(Fintype.card A-1) / Fintype.card A

def sineConnectedIntegral (x : A → ℝ) : ℂ :=
  ∑ s : Setoid A, sineOrderIntegral (sineBlockFreq x s)

theorem sine_order_integral_eq [Nonempty A] (x : A → ℝ) (hz : ∑ i,x i=0)
    (hb : ∑ i, |x i| < 2) : sineOrderIntegral x = (sineOrderAverage x:ℂ) := by
  unfold sineOrderIntegral sineOrderAverage
  push_cast
  congr 2
  apply sum_congr rfl
  intro p hp
  have hp' : p ≠ [] := by
    have hl := labelOrders_length hp
    rw [card_univ] at hl
    exact fun he => Fintype.card_ne_zero (α:=A) (hl.symm.trans (by simp [he]))
  have ht (f : A → ℝ) : (p.map f).sum = ∑ i, f i := by
    rw [←List.sum_toFinset f (mem_labelOrders.mp hp).1,(mem_labelOrders.mp hp).2]
  simpa only [sineWalkIntegral,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_add] using
    (sine_order_overlap p x hp' ((ht x).trans hz) ((ht _).trans_lt hb)).2

theorem sine_block_zero (x : A → ℝ) (hz : ∑ i,x i=0) (s : Setoid A) :
    ∑ c,sineBlockFreq x s c=0 := (sum_fiberwise univ (Quotient.mk s) x).trans hz

theorem sine_block_strict (x : A → ℝ) (hb : ∑ i,|x i|<2) (s : Setoid A) :
    ∑ c,|sineBlockFreq x s c|<2 := by
  apply lt_of_le_of_lt _ hb
  conv_rhs => rw [←sum_fiberwise univ (Quotient.mk s) (fun i => |x i|)]
  exact sum_le_sum (fun c _ => Finset.abs_sum_le_sum_abs x _)

theorem sine_connected_integral_eq [Nonempty A] (x : A → ℝ) (hz : ∑ i,x i=0)
    (hb : ∑ i,|x i|<2) : sineConnectedIntegral x = (sineConnected x:ℂ) := by
  rw [sineConnectedIntegral,sineConnected,Complex.ofReal_sum]
  apply sum_congr rfl
  intro s _
  have : Nonempty (Quotient s) := ⟨Quotient.mk s (Classical.arbitrary A)⟩
  exact sine_order_integral_eq _ (sine_block_zero x hz s) (sine_block_strict x hb s)

theorem sine_connected_integral_higher (x : A → ℝ) (hA : 3 ≤ Fintype.card A)
    (hz : ∑ i,x i=0) (hb : ∑ i,|x i|<2) : sineConnectedIntegral x = 0 := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  rw [sine_connected_integral_eq x hz hb, sine_connected_vanish x hA hz, Complex.ofReal_zero]

theorem sine_connected_integral_pair (x : A → ℝ) (hA : Fintype.card A = 2)
    (hz : ∑ i,x i=0) (hb : ∑ i,|x i|<2) :
    sineConnectedIntegral x = ((1/2:ℝ) * ∑ i, |x i| : ℝ) := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  rw [sine_connected_integral_eq x hz hb, sine_connected_range x (by omega),
    sine_averaged_range_pair x hA hz,neg_mul,neg_neg]

theorem sine_connected_integral_one (x : A → ℝ) (hA : Fintype.card A = 1)
    (hz : ∑ i,x i=0) (hb : ∑ i,|x i|<2) : sineConnectedIntegral x = 1 := by
  obtain ⟨h⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hA
  let _ : Unique A := h
  have hv (i : A) : x i = 0 := by simpa [Subsingleton.elim i (default : A)] using hz
  rw [sine_connected_integral_eq x hz hb]
  suffices he : sineConnected x = 1 by rw [he,Complex.ofReal_one]
  unfold sineConnected
  rw [←sine_cyclic_setoid_unit A hA]
  apply sum_congr rfl
  intro s _
  have : Nonempty (Quotient s) := ⟨Quotient.mk s default⟩
  rw [sine_order_decompose]
  simp [sineBlockFreq,hv]

#print axioms sine_connected_integral_higher
#print axioms sine_connected_integral_pair
#print axioms sine_connected_integral_one
end Work2.Arithmetic
