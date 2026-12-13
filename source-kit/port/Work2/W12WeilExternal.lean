module

public import Work2.W12WeilZetaSource
public import Zeta23.WeilEF.Main
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section

/-! The external theorem is applied at the true zero configuration.
Real zero coordinates use RH. The right side keeps both pole evaluations
and both signed von Mangoldt terms. -/
noncomputable section
open Set MeasureTheory
open scoped FourierTransform ContDiff
namespace Work2.Arithmetic.Weil.Native

/-- RH-only translated Weil identity, with the source's analytic multiplicities.
Fourier data and occurrence weights are genuine and no contour identity is assumed. -/
theorem translated_zeta_zero_identity (rh : RiemannHypothesis) (g : SchwartzMap ℝ ℂ)
    {r l : ℝ} (hb : tsupport (𝓕 (g:ℝ→ℂ))⊆Icc (-r) r) (hl : 0<l) (s : ℝ) :
    let G := 𝓕 (g:ℝ→ℂ)
    let Z := Zeta23.zetaZeroConfig
    Summable (fun ρ : Z.carrier => (Z.mult ρ:ℂ)*g ((l/(2*Real.pi))*(ρ.val.im-s))) ∧
    (∑' ρ : Z.carrier,(Z.mult ρ:ℂ)*g ((l/(2*Real.pi))*(ρ.val.im-s))) =
      extension G l s (Complex.I/2)+extension G l s (-Complex.I/2)
      + (l:ℂ)⁻¹*(∫ x : ℝ, g x*(Zeta23.EF.gammaBracket (s+x/(l/(2*Real.pi))):ℂ))
      + signedPrimes G l s :=
  translated_of_true_zeta_source Zeta23.WeilEF.EF_lit_zetaZeroConfig rh g hb hl s

#print axioms translated_zeta_zero_identity
end Work2.Arithmetic.Weil.Native
