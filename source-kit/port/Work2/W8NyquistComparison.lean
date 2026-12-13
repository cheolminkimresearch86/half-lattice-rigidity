module

public import Work2.W8NyquistCentral
public import Work2.W8NyquistMass
public import Work2.W8NyquistField

@[expose] public section

/-! The frequency comparison underlying the oscillatory second-moment
bound. The central tolerance is one of the seven hypotheses. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform ComplexConjugate
namespace Work2.W8
open Model Cutoffs

private theorem inverse_add {b c : ℝ→ℝ} (hb : Integrable b) (hc : Integrable c) :
    inverseWeight (fun x => b x+c x)=fun u => inverseWeight b u+inverseWeight c u := by
  funext u;simp only [inverseWeight,Complex.ofReal_add,add_mul,integral_add (integrable_wave hb u) (integrable_wave hc u)]

private theorem inverse_scale (b : ℝ→ℝ) (a : ℝ) :
    inverseWeight (fun x => a*b x)=fun u => (a:ℂ)*inverseWeight b u := by
  funext u;simp only [inverseWeight,Complex.ofReal_mul,mul_assoc,integral_const_mul]

theorem nyquist_frequency_comparison {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}
    (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {γ : ℝ} (hg : 0<γ) (hh : γ≤1/16) {B : ℝ→ℝ}
    (hi : AdmissibleWeight B) (hB : ∀ x,B x≤1) (hS : ∀ x,B x≠0 → |x-1|≤γ/20)
    (hG : Integrable (nyquistTest γ hg) (reducedPairMeasure P X)) :
    pairing (reducedPairMeasure P X) (centralWeight γ hg) +
      (9/10)*pairing (reducedPairMeasure P X) B ≤ pairing (reducedPairMeasure P X) (nyquistWeight γ hg) := by
  let μ := reducedPairMeasure P X
  let c := centralWeight γ hg
  let b' := fun x => B (-x)
  let a := (9/20:ℝ)
  let f := fun x => c x+a*(B x+b' x)
  have hc : AdmissibleWeight c := central_admissible hg
  have ci : Integrable c := hc.1.integrable_of_hasCompactSupport hc.2.1
  have bi : Integrable B := hi.1.integrable_of_hasCompactSupport hi.2.1
  have bri : Integrable b' := bi.comp_neg
  have cI : Integrable (inverseWeight c) μ := integrable_cell_reducedPair hX hs hm (continuous_inverseWeight ci).measurable hc.2.2
  have bI : Integrable (inverseWeight B) μ := integrable_cell_reducedPair hX hs hm (continuous_inverseWeight bi).measurable hi.2.2
  have be : inverseWeight b'=fun x => conj (inverseWeight B x) :=
    funext (fun x => (inverseWeight_reflect bi x).trans (inverseWeight_neg _ x))
  have b'I : Integrable (inverseWeight b') μ := by
    rw [be]
    exact Complex.conjCLE.integrable_comp_iff.mpr bI
  have fi : Integrable f := ci.add ((bi.add bri).const_mul _)
  have he : inverseWeight f = fun u => inverseWeight c u+(a:ℂ)*(inverseWeight B u+inverseWeight b' u) := by
    change inverseWeight (fun x => c x+a*(B x+b' x))=_
    rw [inverse_add (b:=c) (c:=fun x => a*(B x+b' x)) ci ((bi.add bri).const_mul a),inverse_scale,inverse_add bi bri]
  have fI : Integrable (inverseWeight f) μ := by rw [he];exact cI.add ((bI.add b'I).const_mul _)
  have hpos := pairing_mono hX hs hm (b:=f) (c:=nyquistWeight γ hg) fi (window_integrable _ _) fI hG (central_edge_domination hg hh hB hS)
  have hlin : pairing μ f=pairing μ c+a*(pairing μ B+pairing μ b') := by
    unfold pairing
    rw [he,integral_add (f:=inverseWeight c) (g:=fun u => (a:ℂ)*(inverseWeight B u+inverseWeight b' u)) cI ((bI.add b'I).const_mul _),integral_const_mul,integral_add bI b'I,
      Complex.add_re,Complex.re_ofReal_mul,Complex.add_re]
  have hr : pairing μ b'=pairing μ B := pairing_reflected _ bi
  rw [hr] at hlin
  change pairing μ f ≤ _ at hpos
  rw [hlin] at hpos
  change pairing μ c + (9/10)*pairing μ B ≤ _
  dsimp [a] at hpos
  linarith

theorem qmass [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Config}
    (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2) (hcell : UnitCellL4 P X)
    {M γ δ : ℝ} (hM : 1≤M) (hg : 0<γ) (hh : γ≤1/16) (hδ : 0<δ) (hd : δ≤1/16)
    {B : ℝ→ℝ} (hi : AdmissibleWeight B) (hB : ∀ x,B x≤1) (hS : ∀ x,B x≠0 → |x-1|≤γ/20)
    (hcentral : |pairing (reducedPairMeasure P X) (centralWeight γ hg)-sinePairing (centralWeight γ hg)|≤γ/100) :
    pairing (reducedPairMeasure P X) B ≤ (10/9)*(
      2*(factorialPairReduced P X).real (Ioo (-δ) δ) + 2*((processIntensity P X).toReal-1)+3*γ+
      γ/100+10^5*δ/γ+2*(factorialPairReduced P X).real (defectSet M δ)+10^4*(γ*M)^(-2:ℤ)) := by
  letI := finiteOnCompacts_reducedPairMeasure hX hm
  have hgi := (qPhi_raw (μ:=reducedPairMeasure P X) (fun j => raw_cell_mass hX hcell j) hM hg (by linarith) hδ hd).1
  have ha := nyquist_frequency_comparison hX hs hm hg hh hi hB hS hgi
  have hb := qPhi hX hm hcell hM hg (by linarith) hδ hd
  linarith only [ha,hb,(abs_le.mp hcentral).1,central_sine_floor hg hh]

#print axioms nyquist_frequency_comparison
#print axioms qmass
end Work2.W8
