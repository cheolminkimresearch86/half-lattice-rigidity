module

public import W15OccInvert

@[expose] public section

/-! Uniform finite-height tensor estimate. The underlying embeddings are
embeddings of occurrence labels, never embeddings of locations. -/
open Finset MeasureTheory
namespace Work2.Arithmetic

theorem tensor_factorial_error {n : ℕ} (h : normalizedCounting) (hn : 2≤n) (hu : n≤4)
    (q : Fin n → ℚ) (D : ℕ) (hd : 0<D) {Δ K τ T : ℝ}
    (hΔ : ((∑ i, (|q i|+1/(D:ℚ)) : ℚ):ℝ) ≤ Δ) (hδ : Δ<2)
    (hK : (Cutoffs.decayBudgetQ 4 (1/(D:ℚ)):ℝ) ≤ K)
    (hτ : 0≤τ) (ht : 1<T) (hord : OrdinaryTolerance h Δ K τ T)
    (F : SchwartzMap (Model.Coordinates n) ℂ)
    (hf : ∀ x, F x=∏ i,modulation (q i) (x i)*(Cutoffs.chi ((1/(D:ℝ))*x i):ℂ)) :
    ‖physicalTest h F T - sineTest F‖ ≤ (occLoss:ℝ)*τ := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨b,g,hb,hw,hs,h1,hk,he⟩ := uniform_taper_bundle q D hd hK
  have hF : ∀ x, F x = ∏ i,g i (x i) := by intro x; simp_rw [hf,he]
  have hh := (physical_factorial_error h hδ hτ ht hord 4 le_rfl (Fin n)
    (by simpa using hu) b g hb (hw.trans_le hΔ) hs h1 hk).2
  rw [sineFactorialValue_eq_sineTest g F hF] at hh
  simp only [physicalFactorial_eq_tuple h g F hF] at hh
  rw [show (occLoss:ℝ) = (1+2^16:ℝ)^4 by exact_mod_cast (rfl : occLoss = (1+2^16:ℕ)^4)]
  rw [physicalTest,div_eq_inv_mul]
  exact hh

#print axioms tensor_factorial_error
end Work2.Arithmetic
