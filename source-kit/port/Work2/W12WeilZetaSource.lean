module

public import Work2.W12WeilRHS
public import Zeta23.ExplicitFormula
public import Zeta23.Statement.SeamClosed
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section

/-! The external theorem is applied at the true zero configuration.
Real zero coordinates use RH. The right side keeps both pole evaluations
and both signed von Mangoldt terms. -/
noncomputable section
open Set MeasureTheory
open scoped FourierTransform ContDiff
namespace Work2.Arithmetic.Weil.Native

/-- Work2's gamma bracket written in the source language with the same
coordinate and the logarithmic derivative expanded. -/
theorem gammaBracket_work2 (r : ℝ) :
    Zeta23.EF.gammaBracket r =
      let p : ℂ := ((1/4:ℝ):ℂ)+((r/2:ℝ):ℂ)*Complex.I
      (deriv Complex.Gamma p / Complex.Gamma p).re - Real.log Real.pi := by
  have hp : 1/(4:ℂ)+Complex.I*r/2 = ((1/4:ℝ):ℂ)+((r/2:ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  unfold Zeta23.EF.gammaBracket Complex.digamma logDeriv
  rw [hp] <;> rfl

/-- Translation of Zeta23's exact literature hypothesis for a zero configuration on the critical line. -/
theorem translated_of_external (Z : Zeta23.ZeroConfig) (hw : Zeta23.EF.EF_lit Z)
    (hg : ∀ ρ : Z.carrier, Zeta23.gammaOf ρ = (ρ.val.im:ℂ)) (g : SchwartzMap ℝ ℂ)
    {r l : ℝ} (hb : tsupport (𝓕 (g:ℝ→ℂ))⊆Icc (-r) r) (hl : 0<l) (s : ℝ) :
    let G := 𝓕 (g:ℝ→ℂ)
    Summable (fun ρ : Z.carrier => (Z.mult ρ:ℂ)*g ((l/(2*Real.pi))*(ρ.val.im-s))) ∧
    (∑' ρ : Z.carrier,(Z.mult ρ:ℂ)*g ((l/(2*Real.pi))*(ρ.val.im-s))) =
      extension G l s (Complex.I/2)+extension G l s (-Complex.I/2)
      + (l:ℂ)⁻¹*(∫ x : ℝ, g x*(Zeta23.EF.gammaBracket (s+x/(l/(2*Real.pi))):ℂ))
      + signedPrimes G l s := by
  dsimp only
  let k := kernel (𝓕 (g:ℝ→ℂ)) l s
  have H := hw k (kernel_smooth (𝓕 g).smooth' _ _) (kernel_compact hb hl _)
  have hZ (ρ : Z.carrier) : Zeta23.paperFT k (Zeta23.gammaOf ρ) = g ((l/(2*Real.pi))*(ρ.val.im-s)) := by
    rw [hg]
    exact transform_kernel_real _ hl _ _
  simp_rw [hZ] at H
  refine ⟨H.1,H.2.trans ?_⟩
  rw [Zeta23.EF.literatureRHS,show Zeta23.paperFT k (Complex.I/2)=extension _ l s (Complex.I/2) from transform_kernel _ hl _ _,
    show Zeta23.paperFT k (-Complex.I/2)=extension _ l s (-Complex.I/2) from transform_kernel _ hl _ _,
    show (1/(2*Real.pi):ℂ)*(∫ r : ℝ, Zeta23.paperFT k r*(Zeta23.EF.gammaBracket r:ℂ)) = _ from transform_external_arch g Zeta23.EF.gammaBracket hl s]
  rw [←translated_prime_terms]
  ring

theorem gammaOf_real (rh : RiemannHypothesis) (ρ : Zeta23.zetaZeroConfig.carrier) :
    Zeta23.gammaOf ρ = (ρ.val.im:ℂ) := by
  have hz : Zeta23.IsNontrivialZero ρ.val := ρ.property
  have hr := Zeta23.RH_implies_on_line rh hz
  unfold Zeta23.gammaOf
  apply (div_eq_iff Complex.I_ne_zero).mpr
  apply Complex.ext <;> simp [hr,Complex.mul_re,Complex.mul_im]

/-- Exact native specialization to the actual zeta strip zeros and the upstream
analytic-order multiplicities. The explicitly supplied argument is the upstream
contour theorem's precise statement. -/
theorem translated_of_true_zeta_source (hw : Zeta23.EF.EF_lit Zeta23.zetaZeroConfig)
    (rh : RiemannHypothesis) (g : SchwartzMap ℝ ℂ)
    {r l : ℝ} (hb : tsupport (𝓕 (g:ℝ→ℂ))⊆Icc (-r) r) (hl : 0<l) (s : ℝ) :
    let G := 𝓕 (g:ℝ→ℂ)
    let Z := Zeta23.zetaZeroConfig
    Summable (fun ρ : Z.carrier => (Z.mult ρ:ℂ)*g ((l/(2*Real.pi))*(ρ.val.im-s))) ∧
    (∑' ρ : Z.carrier,(Z.mult ρ:ℂ)*g ((l/(2*Real.pi))*(ρ.val.im-s))) =
      extension G l s (Complex.I/2)+extension G l s (-Complex.I/2)
      + (l:ℂ)⁻¹*(∫ x : ℝ, g x*(Zeta23.EF.gammaBracket (s+x/(l/(2*Real.pi))):ℂ))
      + signedPrimes G l s :=
  translated_of_external _ hw (gammaOf_real rh) g hb hl s

#print axioms translated_of_true_zeta_source
#print axioms gammaBracket_work2
#print axioms translated_of_external
end Work2.Arithmetic.Weil.Native
