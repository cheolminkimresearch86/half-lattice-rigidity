module

public import Work2.W10ZetaOrder

@[expose] public section

/-! Linear prefix estimate shared by the physical and unfolded summability arguments. -/
noncomputable section
open Filter Finset Set
namespace Work2.Arithmetic
open W10

theorem prefix_linear (h : normalizedCounting) :
    ∃ D : ℝ, 1≤D ∧ ∀ t : ℝ, 0≤t → (((ordinates h).prefixSites t).card:ℝ) ≤ D*(1+t) := by
  let Y := ordinates h
  obtain ⟨A,hA⟩ := eventually_atTop.mp ((normalized_enumeration h).eventually_lt_const (show (1:ℝ)<2 by norm_num))
  let B := max 1 A
  let D : ℝ := 2+(Y.prefixSites B).card
  have hD : (2:ℝ)≤D := by dsimp [D];linarith [Nat.cast_nonneg (α:=ℝ) (Y.prefixSites B).card]
  refine ⟨D,by linarith,?_⟩
  intro t ht
  by_cases hB : B≤t
  · have hh := (div_lt_iff₀ (show 0<t by linarith [le_max_left (1:ℝ) A])).mp (hA t ((le_max_right _ _).trans hB))
    exact hh.le.trans (by nlinarith [mul_le_mul_of_nonneg_right hD ht])
  · have hc : Y.prefixSites t ⊆ Y.prefixSites B := fun i hi => (Y.mem_prefix _ _).mpr (((Y.mem_prefix _ _).mp hi).trans (le_of_not_ge hB))
    have hn : ((Y.prefixSites t).card:ℝ)≤(Y.prefixSites B).card := by exact_mod_cast Finset.card_le_card hc
    dsimp [D] at *
    change ((Y.prefixSites t).card:ℝ) ≤ _
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Y.prefixSites B).card) ht]

#print axioms prefix_linear
end Work2.Arithmetic
