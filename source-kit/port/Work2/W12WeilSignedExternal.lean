module

public import Work2.W12WeilOccurrences
public import Work2.W12WeilExternal

@[expose] public section

/-! The native terminal Weil identity indexed by signed, multiplicity-aware zeta occurrences. -/
noncomputable section
open Set MeasureTheory
open scoped FourierTransform
namespace Work2.Arithmetic.Weil.Native

theorem translated_zeta_occurrence_identity (rh : RiemannHypothesis) (g : SchwartzMap ℝ ℂ)
    {r l : ℝ} (hb : tsupport (𝓕 (g:ℝ→ℂ))⊆Icc (-r) r) (hl : 0<l) (s : ℝ) :
    Summable (fun p : PhysicalSigned => g ((l/(2*Real.pi))*(physicalSignedHeight p-s))) ∧
    (∑' p : PhysicalSigned, g ((l/(2*Real.pi))*(physicalSignedHeight p-s))) =
      translatedRHS g l s :=
  translated_occurrences_of_true_zeta_source Zeta23.WeilEF.EF_lit_zetaZeroConfig rh g hb hl s

theorem translated_fullSigned_zeta_identity (h : normalizedCounting) (rh : RiemannHypothesis)
    (g : SchwartzMap ℝ ℂ) {r l : ℝ} (hb : tsupport (𝓕 (g:ℝ→ℂ))⊆Icc (-r) r)
    (hl : 0<l) (s : ℝ) :
    Summable (fun p : FullSigned => g ((l/(2*Real.pi))*(fullSignedHeight h p-s))) ∧
    (∑' p : FullSigned, g ((l/(2*Real.pi))*(fullSignedHeight h p-s))) =
      translatedRHS g l s :=
  translated_fullSigned_of_true_zeta_source Zeta23.WeilEF.EF_lit_zetaZeroConfig h rh g hb hl s

#print axioms translated_fullSigned_zeta_identity
#print axioms translated_zeta_occurrence_identity
end Work2.Arithmetic.Weil.Native
