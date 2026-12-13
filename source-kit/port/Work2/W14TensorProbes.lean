module
public import Work2.W14TensorTransfer
public import Work2.W14ProbeDecay
public import Work2.W14ProbeMargin
@[expose] public section

/-! Instantiation of the explicit cell and physical estimates for every
certificate tag, with a rational target and a rational physical moment cap. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Finset
namespace Work2.Arithmetic
open Model W8

def gridPrecisionQ (n : ℕ) (K B ε : ℚ) : ℕ :=
  tensorPrecision n K ⌈B⌉₊ (tensorS (ε/4))

noncomputable section

theorem grid_physical_accuracy {n : ℕ} (h : normalizedCounting)
    (F : SchwartzMap (Coordinates n) ℂ) {K σ B ε : ℚ} (hK : 0 ≤ K)
    (hF : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ))) (hσ : 0 < σ)
    (hm : ∀ ξ ∈ Function.support (fourier F), bandwidth ξ ≤ 2-(σ:ℝ))
    (he : 0<ε) {T : ℝ} (ht : 1<T)
    (hB : physicalMeanWeight h n T ≤ (B:ℝ))
    (hg : GridAccuracy h n K σ (gridPrecisionQ n K B ε) T) :
    ‖physicalTest h F T - sineTest F‖ ≤ (ε:ℝ)/4 := by
  obtain ⟨hp,hε⟩ := tensorS_spec (show 0<ε/4 by positivity)
  have hc : physicalMeanWeight h n T ≤ (⌈B⌉₊:ℝ) := hB.trans (by exact_mod_cast Nat.le_ceil B)
  rw [Rat.cast_div,Rat.cast_ofNat] at hε
  exact (physical_tensor_transfer h F hK hF hσ hm _ _ hp ht hc hg).le.trans hε

theorem rationalProbe_cell_rate {t : ℚ} (ht : 0<t) (hu : t≤1/16) (i : CertificateTag)
    (E : ℕ) (hE : 0<E) :
    TensorCellRate (rationalProbe ht hu i).test (rationalProbeK t i) (rationalProbeMargin t i) E := by
  obtain ⟨hK,hF⟩ := rationalProbe_decay ht hu i
  obtain ⟨hσ,hm⟩ := rationalProbe_margin ht hu i
  exact tensor_cell_rate _ hK hF hσ hm E hE

theorem rationalProbe_grid_accuracy (h : normalizedCounting) {t : ℚ}
    (ht : 0<t) (hu : t≤1/16) (i : CertificateTag) {B ε : ℚ} (he : 0<ε)
    {T : ℝ} (hT : 1<T)
    (hB : physicalMeanWeight h i.order T ≤ (B:ℝ))
    (hg : GridAccuracy h i.order (rationalProbeK t i) (rationalProbeMargin t i)
      (gridPrecisionQ i.order (rationalProbeK t i) B ε) T) :
    let F := (rationalProbe ht hu i).test
    ‖physicalTest h F T - sineTest F‖ ≤ (ε:ℝ)/4 := by
  obtain ⟨hK,hF⟩ := rationalProbe_decay ht hu i
  obtain ⟨hσ,hm⟩ := rationalProbe_margin ht hu i
  exact grid_physical_accuracy h _ hK hF hσ hm he hT hB hg

#print axioms gridPrecisionQ
#print axioms grid_physical_accuracy
#print axioms rationalProbe_cell_rate
#print axioms rationalProbe_grid_accuracy
end
end Work2.Arithmetic
