module

public import Work2.W12CountLabels
public import Work2.ArithmeticPhysicalBase

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Match also the full positive physical prefix used in B.1, including the
finitely many (if any) low zeros. Every occurrence carries its analytic order. -/
noncomputable section
open Set Finset Classical
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W10

theorem low_card_as_strip (rh : RiemannHypothesis) :
    Fintype.card LowLabel=stripCount 0 1 := by
  rw [stripCount_sum rh (by norm_num)]
  let S := (posFinite 0 1).toFinset
  let e : lowSites ≃ S := Equiv.subtypeEquivRight (fun t => by
    change t∈lowSites ↔ t∈(posFinite 0 1).toFinset
    simp only [lowSites,Set.mem_setOf_eq,Set.Finite.mem_toFinset,posSites,Set.mem_Ioc]
    tauto)
  let E : LowLabel ≃ (Σ t:S,Fin (multiplicity t.1)) := Equiv.sigmaCongr e (fun _ => Equiv.refl _)
  rw [Fintype.card_congr E,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_attach _ _

theorem countedAtHeight_eq_strip (rh : RiemannHypothesis) {T : ℝ} (hT : 1≤T) :
    countedAtHeight T=(stripCount 0 T:ℝ) := by
  have he : lowPrefix T=Finset.univ := Finset.filter_true_of_mem (fun p _ => p.1.property.2.1.trans hT)
  rw [countedAtHeight,he,Finset.card_univ,low_card_as_strip rh,base_card_as_strip rh hT,add_comm]
  exact_mod_cast stripCount_add rh le_rfl (by norm_num : (0:ℝ)≤1) hT

#print axioms low_card_as_strip
#print axioms countedAtHeight_eq_strip
end Work2.Arithmetic.CountBridge
