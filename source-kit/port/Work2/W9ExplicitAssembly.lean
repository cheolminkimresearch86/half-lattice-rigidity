module

public import Work2.W9PhysicalBudget
public import Work2.ArithmeticWeilBase

@[expose] public section

/-! Exact local Weil formula as an open identity, and the complete
deduction of the translated O(1/log T) estimate from that identity. -/
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform Topology
namespace Work2.Arithmetic
open W10

theorem physical_zero_summable (h : normalizedCounting) (g : SchwartzMap ℝ ℂ)
    {T : ℝ} (hT : 0<Real.log T) (s : ℝ) :
    Summable (fun p : FullSigned => g ((Real.log T/(2*Real.pi))*(fullSignedHeight h p-s))) := by
  obtain ⟨_,H⟩ := physical_compact_budget h hT |s| (abs_nonneg s)
  have hs := (H s le_rfl).1
  let K : ℝ := 2^4*(Finset.Iic (4,0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g
  refine Summable.of_norm_bounded (hs.mul_left K) (fun p=>?_ )
  let x := linearLocation h T s p
  have he : (Real.log T/(2*Real.pi))*(fullSignedHeight h p-s)=x := by dsimp [x,linearLocation,physical];ring
  rw [he]
  change ‖g x‖≤K*(1/(1+|x|)^4)
  rw [mul_one_div,le_div_iff₀ (by positivity)]
  have hp := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(4,0)) (k:=4) (n:=0) le_rfl le_rfl g x
  simpa only [K,Real.norm_eq_abs,norm_iteratedFDeriv_zero,mul_comm] using hp

theorem translated_formula_of_raw_weil (h : normalizedCounting) (hw : RawTranslatedWeil h) :
    TranslatedExplicitFormula h :=
  translated_formula_of_raw_weil_summable h hw (fun g _ _ _ hT s => physical_zero_summable h g hT s)

#print axioms physical_zero_summable
#print axioms translated_formula_of_raw_weil
end Work2.Arithmetic
