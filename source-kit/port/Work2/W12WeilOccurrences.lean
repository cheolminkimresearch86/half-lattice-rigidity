module

public import Work2.W12SignedTerminal
public import Work2.W12SignedComplete
public import Work2.W12WeilZetaSource

@[expose] public section

/-! Specialize the normalized source identity to distinct positive and negative
occurrence labels. Repeated zeros at the same height are counted separately. -/
noncomputable section
open Set MeasureTheory
open scoped FourierTransform
namespace Work2.Arithmetic.Weil.Native

def physicalSignedHeight (p : PhysicalSigned) : ℝ :=
  if p.1 then zetaHeight p.2.val else -zetaHeight p.2.val

def translatedRHS (g : SchwartzMap ℝ ℂ) (l s : ℝ) : ℂ :=
  let G := 𝓕 (g : ℝ→ℂ)
  extension G l s (Complex.I/2)+extension G l s (-Complex.I/2)
    + (l:ℂ)⁻¹*(∫ x : ℝ, g x*(Zeta23.EF.gammaBracket (s+x/(l/(2*Real.pi))):ℂ))
    + signedPrimes G l s

theorem translated_occurrences_of_true_zeta_source (hw : Zeta23.EF.EF_lit Zeta23.zetaZeroConfig)
    (rh : RiemannHypothesis) (g : SchwartzMap ℝ ℂ)
    {r l : ℝ} (hb : tsupport (𝓕 (g:ℝ→ℂ))⊆Icc (-r) r) (hl : 0<l) (s : ℝ) :
    Summable (fun p : PhysicalSigned => g ((l/(2*Real.pi))*(physicalSignedHeight p-s))) ∧
    (∑' p : PhysicalSigned, g ((l/(2*Real.pi))*(physicalSignedHeight p-s))) =
      translatedRHS g l s := by
  let Z := Zeta23.zetaZeroConfig
  let H (z : Z.carrier) := g ((l/(2*Real.pi))*(z.val.im-s))
  let K (p : Σ z : Z.carrier,Fin (Z.mult z)) := H p.1
  let e := signedPhysicalEquiv rh
  obtain ⟨ha,hs⟩ := translated_of_true_zeta_source hw rh g hb hl s
  obtain ⟨hb',he'⟩ := labelled_zero_sum (fun z : Z.carrier => Z.mult z) H ha
  have he (p : PhysicalSigned) : K (e p) = g ((l/(2*Real.pi))*(physicalSignedHeight p-s)) := by
    dsimp only [K,H,e,physicalSignedHeight]
    rw [signedPhysicalEquiv_height]
  exact ⟨(e.summable_iff.mpr hb').congr he, (tsum_congr fun p => (he p).symm).trans
    ((e.tsum_eq K).trans (he'.trans hs))⟩

/-- The manuscript's exact ordered low and high occurrence labels on the
existing Work2 normalized enumeration. -/
theorem translated_fullSigned_of_true_zeta_source (hw : Zeta23.EF.EF_lit Zeta23.zetaZeroConfig)
    (h : normalizedCounting) (rh : RiemannHypothesis) (g : SchwartzMap ℝ ℂ)
    {r l : ℝ} (hb : tsupport (𝓕 (g:ℝ→ℂ))⊆Icc (-r) r) (hl : 0<l) (s : ℝ) :
    Summable (fun p : FullSigned => g ((l/(2*Real.pi))*(fullSignedHeight h p-s))) ∧
    (∑' p : FullSigned, g ((l/(2*Real.pi))*(fullSignedHeight h p-s))) =
      translatedRHS g l s := by
  let e := (fullSignedEquiv h rh).trans (signedPhysicalEquiv rh).symm
  let H (p : PhysicalSigned) := g ((l/(2*Real.pi))*(physicalSignedHeight p-s))
  have he (p : FullSigned) : H (e p) = g ((l/(2*Real.pi))*(fullSignedHeight h p-s)) := by
    have H₁ := signedPhysicalEquiv_height rh (e p)
    have H₂ : signedPhysicalEquiv rh (e p) = fullSignedEquiv h rh p :=
      (signedPhysicalEquiv rh).apply_symm_apply _
    rw [H₂,fullSignedEquiv_height] at H₁
    exact congrArg (fun x : ℝ => g ((l/(2*Real.pi))*(x-s))) H₁.symm
  obtain ⟨ha,hs⟩ := translated_occurrences_of_true_zeta_source hw rh g hb hl s
  exact ⟨(e.summable_iff.mpr ha).congr he,(tsum_congr fun p => (he p).symm).trans ((e.tsum_eq H).trans hs)⟩

#print axioms translated_fullSigned_of_true_zeta_source
#print axioms translated_occurrences_of_true_zeta_source
end Work2.Arithmetic.Weil.Native
