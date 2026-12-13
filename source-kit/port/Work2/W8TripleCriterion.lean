module

public import Work2.W8TripleLocalError
public import Work2.W8TripleErrorGrid

@[expose] public section

/-! Actual finite strict witness for the signed reduced third factorial moment.
The same contraction has a parameter-free exact specialization. -/
noncomputable section
open MeasureTheory Set Classical SchwartzMap
open scoped ENNReal
namespace Work2.W8
open Model Cutoffs

private theorem triple_error_nonneg {K : ℕ} (hK : 3≤K) {r a : ℝ} (hR : r≤1) (ha : 0≤a) :
    0 ≤ tripleApproxError K r a := by
  have hM : 1 ≤ 4*(K:ℝ) := by exact_mod_cast (show 1≤4*K by omega)
  have := Real.log_nonneg hM
  have h : 0≤1-r+a := by linarith
  unfold tripleApproxError
  positivity

/-- Weighted comparison valid for any measure with uniform unit square masses. -/
theorem weighted_triple_error {K : ℕ} (hK : 3≤K) {r a : ℝ} (hr : 1/2≤r) (hR : r≤1) (ha : 0≤a)
    (μ : Measure (Coordinates 2)) {A : ℝ} (hA : 0≤A) (hcell : ∀ p, μ (gapCell p)≤ENNReal.ofReal A)
    (w : Coordinates 2→ℝ) (hw : Measurable w) (hW : ∀ z, |w z|≤1) :
    |(∫ z, targetTriple z * w z ∂μ) - ∫ z, probeTriple r a z * w z ∂μ| ≤ A*tripleApproxError K r a := by
  let t := targetTriple
  let f := probeTriple r a
  have i₀ : Integrable t μ := in_cell_integrable ENNReal.ofReal_ne_top hcell targetTriple_cont.measurable
    (by norm_num : (0:ℝ)≤27) target_cell_bound
  have i₁ : Integrable f μ := in_cell_integrable ENNReal.ofReal_ne_top hcell (probeTriple_cont r a).measurable
    (by norm_num : (0:ℝ)≤64) (probe_cell_bound hr a)
  have mh : ∀ {u : Coordinates 2→ℝ}, Integrable u μ → Integrable (fun z => u z*w z) μ := by
    intro u hu
    simpa only [mul_comm] using! hu.bdd_mul hw.aestronglyMeasurable (ae_of_all μ (fun z => show ‖w z‖ ≤ 1 from hW z))
  let d := fun z => t z*w z-f z*w z
  have hi : Integrable d μ := (mh i₀).sub (mh i₁)
  have hb (z) : |d z|≤|t z - f z| := by
    dsimp only [d]
    rw [←sub_mul,abs_mul]
    simpa only [mul_one] using! mul_le_mul_of_nonneg_left (hW z) (abs_nonneg (t z-f z))
  have hdiff : 0≤1-r+a := by linarith
  have B := triple_error_grid hK μ hA (show 0≤16*((K:ℝ)+1)*(1-r+a) by positivity)
    hcell (fun z => ENNReal.ofReal |d z|)
    (fun p z hz hk => ENNReal.ofReal_le_ofReal ((hb z).trans (triple_small_cell_error hR ha p hz hk))) (by
      intro p z hz
      rw [show (432:ℝ≥0∞)=ENNReal.ofReal 432 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal ((hb z).trans (triple_any_cell_error hr a p hz)))
  rw [← ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun z => abs_nonneg (d z))] at B
  have B' : (∫ z, |d z| ∂μ) ≤ A*tripleApproxError K r a :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA (triple_error_nonneg hK hR ha))).mp B
  rw [← integral_sub (mh i₀) (mh i₁)]
  exact (norm_integral_le_integral_norm d).trans B'

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Config}

theorem triple_probe_criterion (hX : Measurable X) (hst : Stationary P X) (hm : LocalMoment P X 3) (hc : UnitCellL4 P X)
    {K : ℕ} (hK : 3≤K) {r a B h₀ : ℝ} (hr : 1/2≤r) (hR : r≤1) (ha : 0<a) (hB : 0<B)
    (hE : 501*tripleApproxError K r a ≤ h₀/2)
    (hclose : ‖(∫ ω, (X ω).factorialSum (tripleTest r a B ha hB) ∂P) -
      ∫ x : Coordinates 3, tripleTest r a B ha hB x * (sineDensity x : ℂ)‖ ≤ h₀/2) :
    |∫ z : Coordinates 2, tripleS (z 0) (z 1) ∂factorialReduced P X 2| ≤ h₀ := by
  have hμ := weighted_triple_error hK hr hR ha.le (factorialReduced P X 2) (A:=500) (by norm_num)
    (fun p => by simpa using! triple_cell_mass hX hc p.1 p.2) (fun _ => 1) measurable_const (fun _ => by norm_num)
  have hν := weighted_triple_error hK hr hR ha.le volume (A:=1) (by norm_num)
    (fun p => by simp [volume_gapCell]) refDensity refDensity_meas (fun z => abs_sineDensity_le_one _)
  rw [tripleTest_source hX hst hm hc hr ha hB,tripleTest_ref r a B ha hB,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hclose
  simp only [mul_one] at hμ
  rw [targetTriple_ref_zero,zero_sub,abs_neg,one_mul] at hν
  change |∫ z, targetTriple z ∂factorialReduced P X 2| ≤ _
  apply abs_le.mpr
  rcases abs_le.mp hμ with ⟨h₁,h₂⟩
  rcases abs_le.mp hclose with ⟨h₃,h₄⟩
  rcases abs_le.mp hν with ⟨h₅,h₆⟩
  constructor <;> linarith

/-- A single strictly admissible Schwartz test, independent of the process. -/
theorem finite_triple_witness {h₀ : ℝ} (hh : 0<h₀) :
    ∃ F : SchwartzMap (Coordinates 3) ℂ, StrictTest F ∧
      ∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {X' : Ω' → Config},
      Measurable X' → Stationary P' X' → LocalMoment P' X' 3 → UnitCellL4 P' X' →
      ‖(∫ ω, (X' ω).factorialSum F ∂P')- ∫ x, F x * (sineDensity x : ℂ)‖ ≤ h₀/2 →
      |∫ z : Coordinates 2, tripleS (z 0) (z 1) ∂factorialReduced P' X' 2| ≤ h₀ := by
  obtain ⟨K,hK,r,a,B,hr,hR,ha,hB,hband,hE⟩ := exists_triple_parameters hh
  refine ⟨_,strict_tripleTest (show 0≤(r:ℝ) by linarith) ha hB hband,?_⟩
  intro Ω' m P' hP X' hX hst hm hc hclose
  exact triple_probe_criterion hX hst hm hc hK hr hR.le ha hB hE hclose

theorem triple_signed_exact (hX : Measurable X) (hst : Stationary P X) (hm : LocalMoment P X 3)
    (hc : UnitCellL4 P X) (h3 : Matches P X 3) :
    (∫ z : Coordinates 2, tripleS (z 0) (z 1) ∂factorialReduced P X 2) = 0 := by
  by_contra hn
  have hp := abs_pos.mpr hn
  obtain ⟨F,hF,h⟩ := finite_triple_witness (half_pos hp)
  have H := h hX hst hm hc (by rw [h3 F hF,sub_self,norm_zero];positivity)
  linarith

#print axioms weighted_triple_error
#print axioms triple_probe_criterion
#print axioms finite_triple_witness
#print axioms triple_signed_exact
end Work2.W8
