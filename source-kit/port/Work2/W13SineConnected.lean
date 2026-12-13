module
public import Work2.W13SineRange
public import Work2.W13SineSplitCancel
@[expose] public section
/-! The connected single-cycle frequency kernel. A cycle of m nonempty
blocks has m linear representations. The factor 1/m compensates for them. -/
noncomputable section
open Finset Classical
namespace Work2.Arithmetic
local instance instSetoidConnected (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _
local instance instQuotientConnected {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _
variable {A : Type*} [Fintype A]

def sineBlockFreq (x : A → ℝ) (s : Setoid A) (c : Quotient s) : ℝ :=
  ∑ i : A with Quotient.mk s i = c, x i

def sineOrderAverage (x : A → ℝ) : ℝ :=
  (∑ p ∈ labelOrders univ,
    (1 - (prefixPeak (p.map x) + prefixPeak (p.map fun i => -x i)))) *
      (-1:ℝ)^(Fintype.card A-1) / Fintype.card A

def sineConnected (x : A → ℝ) : ℝ :=
  ∑ s : Setoid A, sineOrderAverage (sineBlockFreq x s)

theorem sine_order_decompose [Nonempty A] (x : A → ℝ) :
    sineOrderAverage x =
    (-1:ℝ)^(Fintype.card A-1) * (Fintype.card A-1).factorial -
    ∑ U : Finset A, |∑ i ∈ U, x i| * (U.card-1).factorial * Uᶜ.card.factorial *
      (-1:ℝ)^(Fintype.card A-1) / Fintype.card A := by
  rw [sineOrderAverage,sum_sub_distrib,sine_range_sum,sum_const,card_labelOrders,card_univ,
    nsmul_eq_mul,mul_one,sub_mul,sub_div,←sum_div,←sum_mul]
  congr 1
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α:=A))
  rw [hk,Nat.succ_eq_add_one,Nat.factorial_succ,Nat.add_sub_cancel]
  push_cast
  field_simp

theorem sine_connected_range (x : A → ℝ) (hA : 2 ≤ Fintype.card A) :
    sineConnected x =
    -(∑ s : Setoid A, ∑ U : Finset (Quotient s),
      |∑ c ∈ U, ∑ i : A with Quotient.mk s i = c, x i| *
        (U.card-1).factorial * Uᶜ.card.factorial *
        (-1:ℝ)^(Fintype.card (Quotient s)-1) / Fintype.card (Quotient s)) := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hn (s : Setoid A) : Nonempty (Quotient s) := ⟨Quotient.mk s (Classical.arbitrary A)⟩
  unfold sineConnected
  rw [sum_congr rfl (fun s _ => @sine_order_decompose _ _ (hn s) (sineBlockFreq x s)),
    sum_sub_distrib,sine_cyclic_setoid_cancel A hA,zero_sub]
  simp only [Finset.card_compl,sineBlockFreq]

/-- Higher connected kernels vanish identically after the strict-band
overlap is reduced to one minus the range of the closed walk. -/
theorem sine_connected_vanish (x : A → ℝ) (hA : 3 ≤ Fintype.card A) (hz : ∑ i,x i=0) :
    sineConnected x = 0 := by
  rw [sine_connected_range x (by omega),sine_averaged_range_cancel x hA hz,neg_zero]

#print axioms sine_connected_vanish
end Work2.Arithmetic
