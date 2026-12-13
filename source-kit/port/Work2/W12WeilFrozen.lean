module

public import Work2.W12WeilSignedExternal
public import Work2.ArithmeticWeilBase
public import W12ActualCount

@[expose] public section

/-! The actual analytic contour formula and Riemann–von Mangoldt theorem discharge
the two frozen Work2 explicit-formula predicates under Mathlib's RH. -/
noncomputable section
open Set MeasureTheory
open scoped FourierTransform
namespace Work2.Arithmetic.Weil.Native

private theorem signedPrimes_work2 (G : ℝ→ℂ) (T s : ℝ) :
    signedPrimes G (Real.log T) s = primeSeries T G s := by
  unfold signedPrimes primeSeries
  apply tsum_congr
  intro n
  apply Finset.sum_congr rfl
  intro e _
  cases e <;> simp [primeHeightPhase, neg_div]

private theorem extension_work2 (g : SchwartzMap ℝ ℂ) (l s : ℝ) (z : ℂ) :
    extension (𝓕 (g:ℝ→ℂ)) l s z =
      spectralExtension g ((l/(2*Real.pi):ℝ)*(z-s)) := by
  have he : 2*(Real.pi:ℂ)*Complex.I*(((l/(2*Real.pi):ℝ):ℂ)*(z-s)) =
      (l:ℂ)*Complex.I*(z-s) := by
    push_cast
    field_simp [Real.pi_ne_zero] <;> ring
  unfold extension spectralExtension laplaceTest
  rw [he]

theorem translatedRHS_work2 (g : SchwartzMap ℝ ℂ) (T s : ℝ) :
    translatedRHS g (Real.log T) s =
      localPolar g T s (1/2)+localPolar g T s (-1/2)+
      archimedeanTerm g gammaOmega T s (Real.log T/(2*Real.pi)) + primeSeries T (𝓕 (g:ℝ→ℂ)) s := by
  have hγ : Zeta23.EF.gammaBracket = gammaOmega := funext gammaBracket_work2
  have hp : ((1/2:ℝ):ℂ)*Complex.I=Complex.I/2 := by push_cast; ring
  have hn : ((-1/2:ℝ):ℂ)*Complex.I= -Complex.I/2 := by push_cast; ring
  simp only [translatedRHS,extension_work2,localPolar,archimedeanTerm,hγ,signedPrimes_work2,hp,hn]

theorem rawTranslatedWeil_of_rh (h : normalizedCounting) (rh : RiemannHypothesis) :
    RawTranslatedWeil h := by
  intro g r hr hb T s ht
  have hT : 1<T := (by linarith [Real.add_one_le_exp (7:ℝ)] : (1:ℝ)<Real.exp 7).trans_le ht
  exact (translated_fullSigned_zeta_identity h rh g hb (Real.log_pos hT) s).2.trans
    (translatedRHS_work2 g T s)

theorem translatedExplicitFormula_of_rh (h : normalizedCounting) (rh : RiemannHypothesis) :
    TranslatedExplicitFormula h :=
  translated_formula_of_raw_weil_summable h (rawTranslatedWeil_of_rh h rh)
    (fun g _ hb _ hl s => (translated_fullSigned_zeta_identity h rh g hb hl s).1)

theorem actualRawTranslatedWeil (rh : RiemannHypothesis) :
    RawTranslatedWeil (CountBridge.actual_normalizedCounting rh) :=
  rawTranslatedWeil_of_rh _ rh

theorem actualTranslatedExplicitFormula (rh : RiemannHypothesis) :
    TranslatedExplicitFormula (CountBridge.actual_normalizedCounting rh) :=
  translatedExplicitFormula_of_rh _ rh

#print axioms translatedRHS_work2
#print axioms actualRawTranslatedWeil
#print axioms actualTranslatedExplicitFormula
end Work2.Arithmetic.Weil.Native
