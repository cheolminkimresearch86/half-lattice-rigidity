module

public import Work2.W8SpecifiedBump
public import Work2.W8RobustTripleMass
public import Work2.W8Taper
public import Work2.TripleProduct
public import Work2.AnchorBump
public import Work2.Dilate
public import Work2.SineReference

@[expose] public section

noncomputable section
open MeasureTheory Set Classical SchwartzMap
open scoped ENNReal FourierTransform
namespace Work2.W8
open Model Cutoffs

def targetTriple (z : Coordinates 2) := tripleS (z 0) (z 1)
def probeTriple (r a : ℝ) (z : Coordinates 2) :=
  tripleS (r*z 0) (r*z 1) * (chi (a*z 0)*chi (a*z 1))
def refDensity (z : Coordinates 2) := sineDensity ![0,z 0,z 1]

def tripleTest (r a B : ℝ) (ha : 0<a) (hB : 0<B) : SchwartzMap (Coordinates 3) ℂ :=
  regularizedTriple r (anchoredTriple (Cutoffs.paperAnchor B hB) (dilateSchwartz chiTest a ha))

theorem targetTriple_cont : Continuous targetTriple := by unfold targetTriple tripleS; fun_prop
theorem probeTriple_cont (r a : ℝ) : Continuous (probeTriple r a) := by
  have hc : Continuous chi := by simpa only [Function.comp_def,chiTest_apply,Complex.ofReal_re] using! Complex.continuous_re.comp chiTest.continuous
  unfold probeTriple tripleS
  fun_prop (disch := assumption)

theorem refDensity_meas : Measurable refDensity := by
  apply sineGram_det_measurable
  intro i
  fin_cases i <;> first | exact measurable_const | exact measurable_pi_apply _

theorem strict_tripleTest {r a B : ℝ} (hr : 0≤r) (ha : 0<a) (hB : 0<B) (hband : 2*r+(B+4*a)<2) :
    StrictTest (tripleTest r a B ha hB) := by
  apply strict_regularizedTriple hr hband
  apply bandwidth_anchoredTriple
  · exact Cutoffs.paperAnchor_band hB
  · exact dilateSchwartz_support chiTest a ha chiTest_band

theorem tripleTest_apply (r a B : ℝ) (ha : 0<a) (hB : 0<B) (x : Coordinates 3) :
    tripleTest r a B ha hB x =
      Cutoffs.paperAnchor B hB (x 0) * (probeTriple r a (anchorChart x).2 : ℂ) := by
  simp only [tripleTest,regularizedTriple_apply,absoluteTriple,realTriple,anchoredTriple_apply,
    dilateSchwartz_apply,chiTest_apply,probeTriple,anchorChart,tripleS,Complex.ofReal_mul]
  simp only [Fin.succ_zero_eq_one,show (1:Fin 2).succ=(2:Fin 3) by decide,
    mul_sub,smul_eq_mul,mul_comm a,sub_sub_sub_cancel_right]
  ring


theorem tripleTest_ref (r a B : ℝ) (ha : 0<a) (hB : 0<B) :
    (∫ x : Coordinates 3, tripleTest r a B ha hB x * (sineDensity x : ℂ)) =
      ((∫ z : Coordinates 2, probeTriple r a z * refDensity z : ℝ):ℂ) := by
  rw [tripleTest,ref_regularized_anchoredTriple,Cutoffs.paperAnchor_integral,one_mul,
    ← (volume_preserving_finTwoArrow ℝ).integral_comp' _,← integral_complex_ofReal]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  simp only [dilateSchwartz_apply,chiTest_apply,realTriple,probeTriple,refDensity,tripleS,Complex.ofReal_mul]
  change _ = (_ * (sineDensity ![0,z 0,z 1] : ℂ))
  simp only [show (MeasurableEquiv.finTwoArrow z).1=z 0 from rfl,
    show (MeasurableEquiv.finTwoArrow z).2=z 1 from rfl,mul_sub,smul_eq_mul,
    mul_comm (z 0) a,mul_comm (z 1) a]


theorem targetTriple_ref_zero :
    (∫ z : Coordinates 2, targetTriple z * refDensity z) = 0 := by
  have H := continuous_sine_triple_integral_zero
  rw [← (volume_preserving_finTwoArrow ℝ).integral_comp' (fun z : ℝ×ℝ => realTriple 1 z * sineDensity ![0,z.1,z.2])] at H
  simpa only [realTriple,one_mul,targetTriple,tripleS,refDensity] using! H

theorem volume_gapCell (p : ℤ×ℤ) : volume (gapCell p) = 1 := by
  let S := Ico (p.1:ℝ) (p.1+1) ×ˢ Ico (p.2:ℝ) (p.2+1)
  have e : gapCell p = (MeasurableEquiv.finTwoArrow : Coordinates 2 ≃ᵐ ℝ×ℝ) ⁻¹' S := rfl
  rw [e,(volume_preserving_finTwoArrow ℝ).measure_preimage ((measurableSet_Ico.prod measurableSet_Ico : MeasurableSet S).nullMeasurableSet)]
  simp [S,Measure.volume_eq_prod ℝ ℝ,Real.volume_Ico]

private theorem scaled_grid_factor {r : ℝ} (hr : 1/2≤r) (i : ℤ) (x : ℝ) (hx : |x-(i:ℝ)|≤1) :
    |sineKernel (r*x)| ≤ 4*gridWeight i := by
  refine (abs_sineKernel_scaled_le r x hr).trans ?_
  have hi : |(i:ℝ)| ≤ |x|+1 := by
    have e := abs_add_le x (-(x-(i:ℝ)))
    rw [abs_neg,show x + -(x-(i:ℝ))=(i:ℝ) by ring] at e
    linarith
  unfold gridWeight
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [abs_nonneg x]

theorem probe_cell_bound {r : ℝ} (hr : 1/2≤r) (a : ℝ) (p : ℤ×ℤ)
    {z : Coordinates 2} (hz : z ∈ gapCell p) : |probeTriple r a z| ≤ 64*gridTriple p := by
  have hx : |z 0-(p.1:ℝ)|≤1 := abs_le.mpr ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
  have hy : |z 1-(p.2:ℝ)|≤1 := abs_le.mpr ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have hd : |(z 0-z 1)-((p.1-p.2:ℤ):ℝ)|≤1 := by
    push_cast;exact abs_le.mpr ⟨by linarith [hz.1.1,hz.2.2],by linarith [hz.2.1,hz.1.2]⟩
  have hχ (t : ℝ) : |chi t| ≤ 1 := by rw [abs_of_nonneg (chi_nonneg _)]; exact chi_le_one _
  unfold probeTriple tripleS
  rw [← mul_sub]
  simp only [abs_mul]
  calc
    _ ≤ (4*gridWeight p.1)*(4*gridWeight p.2)*(4*gridWeight (p.1-p.2))*(1*1) := by
      have := gridWeight_pos p.1
      have := gridWeight_pos p.2
      have := gridWeight_pos (p.1-p.2)
      gcongr <;> try positivity
      · exact scaled_grid_factor hr _ _ hx
      · exact scaled_grid_factor hr _ _ hy
      · exact scaled_grid_factor hr _ _ hd
      · exact hχ _
      · exact hχ _
    _ = _ := by unfold gridTriple; ring

theorem target_cell_bound (p : ℤ×ℤ) {z : Coordinates 2} (hz : z∈gapCell p) :
    |targetTriple z| ≤ 27*gridTriple p := by
  exact (triple_cell_envelope p.1 p.2 hz.1 hz.2).trans_eq (by unfold gridTriple;ring)

theorem in_cell_integrable {μ : Measure (Coordinates 2)} {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hc : ∀ p, μ (gapCell p) ≤ A) {f : Coordinates 2 → ℝ} (hf : Measurable f) {c : ℝ} (hc0 : 0 ≤ c)
    (hb : ∀ p, ∀ z ∈ gapCell p, |f z| ≤ c*gridTriple p) : Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable,?_⟩
  apply lt_of_le_of_lt (lintegral_grid_cover μ _ (fun p => ENNReal.ofReal c * ENNReal.ofReal (gridTriple p)) (by
    intro p z hz
    rw [← ofReal_norm_eq_enorm,Real.norm_eq_abs,← ENNReal.ofReal_mul hc0]
    exact ENNReal.ofReal_le_ofReal (hb p z hz))) ?_
  calc
    _ ≤ ∑' p, (ENNReal.ofReal c*ENNReal.ofReal (gridTriple p))*A := ENNReal.tsum_le_tsum fun p => mul_le_mul_right (hc p) _
    _ = ENNReal.ofReal c*(∑' p,ENNReal.ofReal (gridTriple p))*A := by rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (gridTriple_total.trans_lt (by norm_num))) hA.lt_top

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Config}

theorem tripleTest_source (hX : Measurable X) (hst : Stationary P X) (hm : LocalMoment P X 3) (hc : UnitCellL4 P X)
    {r a B : ℝ} (hr : 1/2≤r) (ha : 0<a) (hB : 0<B) :
    (∫ ω, (X ω).factorialSum (tripleTest r a B ha hB) ∂P) =
      ((∫ z, probeTriple r a z ∂factorialReduced P X 2 : ℝ):ℂ) := by
  let ν := factorialReduced P X 2
  have hI : Integrable (probeTriple r a) ν := in_cell_integrable (A:=500) (by norm_num)
    (fun p => triple_cell_mass hX hc p.1 p.2) (probeTriple_cont _ _).measurable (by norm_num : 0≤(64:ℝ)) (probe_cell_bound hr a)
  let f (z : Coordinates 2) := (probeTriple r a z : ℂ)
  have hf : Integrable f ν := hI.ofReal
  let w := Cutoffs.paperAnchor B hB
  letI := tupleAnchorLaw_finiteOnCompacts hX 2 false hm
  letI : IsFiniteMeasureOnCompacts ν := finiteOnCompacts_unitSlice _
  have H := factorial_integral_anchor hX hst 2 hm (w.integrable.mul_prod hf)
  rw [← integral_prod _ (w.integrable.mul_prod hf), integral_prod_mul w f, Cutoffs.paperAnchor_integral,one_mul] at H
  rw [← integral_complex_ofReal]
  have eq : (tripleTest r a B ha hB : _ → ℂ) = (fun z : ℝ×Coordinates 2 => w z.1 * f z.2) ∘ anchorChart := by
    funext x
    exact tripleTest_apply _ _ _ ha hB x
  rw [eq]; exact H

#print axioms strict_tripleTest
#print axioms tripleTest_ref
#print axioms tripleTest_source
end Work2.W8
