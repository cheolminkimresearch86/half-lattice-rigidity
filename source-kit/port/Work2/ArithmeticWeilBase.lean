module

public import Work2.ArithmeticTranslatedBase
public import Work2.W9Digamma
public import Work2.W9PoleEstimate

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform Topology
namespace Work2.Arithmetic

def localPolar (g : SchwartzMap ℝ ℂ) (T s σ : ℝ) : ℂ :=
  spectralExtension g ((Real.log T/(2*Real.pi):ℝ)*((σ:ℂ)*Complex.I-s))

/-- Raw signed zero/prime equality. The poles have positive signs, and the
von Mangoldt sum contains the minus sign of the explicit formula. -/
def RawTranslatedWeil (h : normalizedCounting) : Prop :=
  ∀ (g : SchwartzMap ℝ ℂ) (r : ℝ), 0≤r → tsupport (𝓕 (g:ℝ→ℂ)) ⊆ Icc (-r) r →
    ∀ T s : ℝ, Real.exp 7≤T →
      physicalZeroStatistic h g s T = localPolar g T s (1/2) + localPolar g T s (-1/2) +
        archimedeanTerm g gammaOmega T s (Real.log T/(2*Real.pi)) + primeSeries T (𝓕 (g:ℝ→ℂ)) s

private theorem pole_decay {D r a T : ℝ} (hD : 0≤D) (ha : 0<a) (hT : 1<T)
    (hl : 1≤Real.log T) (j : ℕ) (hj : r/2≤j) (hj' : 1≤j) :
    D*T^(r/2)/(a*T*Real.log T)^j ≤ (D/a^j)/Real.log T := by
  have ht := zero_lt_one.trans hT
  have hp := Real.rpow_le_rpow_of_exponent_le hT.le hj
  rw [Real.rpow_natCast] at hp
  have hlog := zero_lt_one.trans_le hl
  have hJ : Real.log T≤(Real.log T)^j := by simpa using pow_le_pow_right₀ hl hj'
  calc
    _ ≤ D*T^j/(a*T*Real.log T)^j := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hD) (by positivity)
    _ = (D/a^j)/(Real.log T)^j := by rw [mul_pow,mul_pow];field_simp [ha.ne',ht.ne',hlog.ne']
    _ ≤ _ := div_le_div_of_nonneg_left (div_nonneg hD (pow_nonneg ha.le _)) hlog hJ

def explicitWeilConstant (g : SchwartzMap ℝ ℂ) (r a b : ℝ) : ℝ :=
  let j := ⌈r/2⌉₊+1
  2*((∫ x : ℝ, ‖iteratedDeriv j (𝓕 (g:ℝ→ℂ)) x‖)/a^j) +
    (38+b+1/a)*(∫ x : ℝ,(1+|x|)*‖g x‖)

theorem translated_formula_with_constant (h : normalizedCounting) (hw : RawTranslatedWeil h)
    (hsum : ∀ (g : SchwartzMap ℝ ℂ) (r : ℝ), tsupport (𝓕 (g:ℝ→ℂ)) ⊆ Icc (-r) r →
      ∀ {T : ℝ}, 0<Real.log T → ∀ s : ℝ,
      Summable (fun p : FullSigned => g ((Real.log T/(2*Real.pi))*(fullSignedHeight h p-s)))) 
    (g : SchwartzMap ℝ ℂ) (r a b : ℝ) (hr : 0≤r) (ha : 0<a) (hab : a<b)
    (hs : tsupport (𝓕 (g:ℝ→ℂ)) ⊆ Icc (-r) r) :
    0≤explicitWeilConstant g r a b ∧ ∀ T : ℝ, Real.exp 7≤T → ∀ s∈Icc (a*T) (b*T),
      Summable (fun p : FullSigned => g ((Real.log T/(2*Real.pi))*(fullSignedHeight h p-s))) ∧
      ‖physicalZeroStatistic h g s T-(∫ x,g x)-primeSeries T (𝓕 (g:ℝ→ℂ)) s‖ ≤
        explicitWeilConstant g r a b / Real.log T := by
  let j := ⌈r/2⌉₊+1
  let D := ∫ x : ℝ, ‖iteratedDeriv j (𝓕 (g:ℝ→ℂ)) x‖
  let K := D/a^j
  let B := (38+b+1/a)*(∫ x : ℝ,(1+|x|)*‖g x‖)
  have hD : 0≤D := integral_nonneg (fun _=>norm_nonneg _)
  have hK : 0≤K := div_nonneg hD (pow_nonneg ha.le _)
  have hB : 0≤B := mul_nonneg (by have hb := ha.trans hab;positivity) (integral_nonneg (fun x=>mul_nonneg (by positivity) (norm_nonneg _)))
  change 0≤2*K+B ∧ _
  refine ⟨by positivity,?_⟩
  intro T ht s hs'
  have hT : 1<T := (by linarith [Real.add_one_le_exp (7:ℝ)] : (1:ℝ)<Real.exp 7).trans_le ht
  have hl : 7≤Real.log T := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ht
  have hα : 1≤Real.log T/(2*Real.pi) := (le_div_iff₀ (by positivity)).2 (by linarith [Real.pi_lt_d2])
  refine ⟨hsum g r hs (Real.log_pos hT) s,?_⟩
  have hder (σ : ℝ) (hσ : |σ|≤1/2) : ‖localPolar g T s σ‖≤K/Real.log T :=
    (schwartz_pole_bound g ((subset_tsupport _).trans hs) hr hT ha hs'.1 hσ j).trans
      (pole_decay hD ha hT (by linarith) j ((Nat.le_ceil (r/2)).trans (by dsimp [j];push_cast;linarith)) (by dsimp [j];omega))
  have hgam := gammaOmega_convolution g hT ha hα hs'.1 hs'.2
  rw [hw g r hr hs T s ht]
  let A := archimedeanTerm g gammaOmega T s (Real.log T/(2*Real.pi))-(∫ x,g x)
  change ‖_+_+_+_ - _ - _‖ ≤ _
  rw [show localPolar g T s (1/2)+localPolar g T s (-1/2)+archimedeanTerm g gammaOmega T s (Real.log T/(2*Real.pi))+primeSeries T (𝓕 (g:ℝ→ℂ)) s-(∫ x,g x)-primeSeries T (𝓕 (g:ℝ→ℂ)) s=
      (localPolar g T s (1/2)+localPolar g T s (-1/2))+A by dsimp [A];ring]
  have hh := (norm_add_le (localPolar g T s (1/2)+localPolar g T s (-1/2)) A).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (hder (1/2) (by rw [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])) (hder (-1/2) (by norm_num [abs_of_nonneg,abs_of_nonpos])))) hgam)
  change _ ≤ K/Real.log T+K/Real.log T+B/Real.log T at hh
  exact hh.trans_eq (by change _=(2*K+B)/Real.log T;ring)

theorem translated_formula_of_raw_weil_summable (h : normalizedCounting) (hw : RawTranslatedWeil h)
    (hsum : ∀ (g : SchwartzMap ℝ ℂ) (r : ℝ), tsupport (𝓕 (g:ℝ→ℂ)) ⊆ Icc (-r) r →
      ∀ {T : ℝ}, 0<Real.log T → ∀ s : ℝ,
      Summable (fun p : FullSigned => g ((Real.log T/(2*Real.pi))*(fullSignedHeight h p-s)))) :
    TranslatedExplicitFormula h := by
  intro g r a b hr ha hab hs
  exact ⟨explicitWeilConstant g r a b, translated_formula_with_constant h hw hsum g r a b hr ha hab hs⟩

#print axioms translated_formula_with_constant
#print axioms translated_formula_of_raw_weil_summable
end Work2.Arithmetic
