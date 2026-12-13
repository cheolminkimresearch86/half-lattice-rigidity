module

public import Work2.W8RationalProbes

@[expose] public section

/-! The rational recipe certifies the seven physical inequalities with its exact, positive,
common rational tolerance. All test choices have explicit pointwise formulas. -/
noncomputable section
open MeasureTheory Set SchwartzMap
namespace Work2.W8
open Model Quantitative Cutoffs Band

theorem rational_certificate {t : ℚ} (ht : 0<t) (hu : t≤1/16)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω→Config}
    (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 4)
    (h : ∀ i∈certificateTags, factorialTestDiscrepancy P X (rationalProbe ht hu i).test ≤ (accuracyQ t:ℝ)) :
    SevenBounds P X (t:ℝ) (by exact_mod_cast ht) := by
  let L := Lscale t
  let a : ℝ := windowTaperQ t
  let f := innerPolynomial t (by exact_mod_cast ht)
  let n := tripleAccuracyIndex t
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht
  have hu' : (t:ℝ)≤1/16 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using! (show (t:ℝ)≤((1/16:ℚ):ℝ) by exact_mod_cast hu)
  have hu1 : t≤1 := by linarith
  have hu1' : (t:ℝ)≤1 := by exact_mod_cast hu1
  have hL : 0<L := by unfold L Lscale;positivity
  have get (i : CertificateTag) : factorialTestDiscrepancy P X (rationalTest ht hu i) ≤ familyAccuracy t :=
    (h i (mem_certificateTags i)).trans_eq (accuracy_cast t)
  obtain ⟨E1,E2,E3,E4,E5,E6,E7⟩ := family_accuracy_budgets ht' hu'
  have ET := triple_accuracy_lower ht' hu1'
  have W {m : ℕ} (hm : m≤4) {c : ℝ} (hc : 0≤c) (hc' : c≤2) :
      |a| * taperConstant m (5^m) c L ≤ familyAccuracy t :=
    (windowTaperQ_error ht hu1 hm hc hc').trans_eq (accuracy_cast t)
  have hm1 := hm.lower hX (by decide : 1≤4)
  have hm2 := hm.lower hX (by decide : 2≤4)
  have hm3 := hm.lower hX (by decide : 3≤4)
  have hi : |(processIntensity P X).toReal-1| ≤ (t:ℝ)^2/400 := by
    rw [←intensityWitness_discrepancy hX hs hm1]
    exact (get .intensity).trans E2
  have hi' : |(processIntensity P X).toReal-1|≤(t:ℝ)/400 :=
    hi.trans (by nlinarith [mul_le_mul_of_nonneg_left hu1' ht'.le])
  have hi'' : |(processIntensity P X).toReal-1|≤(t:ℝ)/100 := hi'.trans (by linarith)
  have hc : UnitCellL4 P X := unitCellL4_of_tensorTolerance hX hs hm (fun i => (get (.cell i)).trans E1)
  refine ⟨hi'',hc,?_,?_,?_,?_,?_⟩
  · obtain ⟨hK,hr,hR,ha,hB,hband,hE⟩ := triple_parameters_at n
    apply triple_probe_criterion hX hs hm3 hc hK hr hR.le ha hB _ ((get .triple).trans ET)
    have hh := (tripleAccuracyIndex_spec ht).trans_eq (accuracy_cast t)
    change 1/((n:ℝ)+1)≤familyAccuracy t at hh
    have hn : 0≤1/((n:ℝ)+1) := by positivity
    exact hE.trans (by linarith)
  · exact (central_prescribed ht' hu').2 hX hs hm2 ((get .central).trans E3) hi'
  · apply density_variance_from_integral ht' hu' hX hs hm2 hc hi
    apply pair_transfer_provided ht' (by positivity : 0<L^2*(t:ℝ)^2/200) (density_pair_meas L) (by norm_num : (0:ℝ)≤1)
      (fun x=>by simpa only [one_mul] using! density_pair_bound L x) ((W (by decide) (by norm_num) (by norm_num)).trans E4)
      _ (windowBundle_formula ht hu .density) P X hX hc
    exact (get (.window .density)).trans E4
  · have hw := (innerPolynomial_continuous ht').measurable
    have hf := inner_mark_le_one ht' (by linarith)
    apply weighted_phys_variance ht' hu' rfl hX hc
    apply eight_discrepancies_from_errors ht' hL hw hf ((W (by decide) (by norm_num) (by norm_num)).trans E6)
      (fun d => (W (by cases d <;> decide) (by norm_num) (by norm_num)).trans E7) P X hX hc
    obtain ⟨hI,hD⟩ := weighted_L1 hw hf hX hc hL
    constructor
    · rw [taperedDiscrepancy_eq_test (g:=pairKernel (innerPolynomial t ht') L) (a:=a) hX hI (windowBundle ht hu .mean)
        (fun x=>by simpa only [coordinateTaper,Complex.ofReal_mul,Complex.ofReal_prod] using! windowBundle_formula ht hu .mean x)]
      exact (get (.window .mean)).trans E6
    · intro d
      rw [taperedDiscrepancy_eq_test (a:=a) hX (hD d) (windowBundle ht hu (.square d))
        (fun x=>by simpa only [coordinateTaper,Complex.ofReal_mul,Complex.ofReal_prod] using! windowBundle_formula ht hu (.square d) x)]
      exact (get (.window (.square d))).trans E7
  · apply difference_mean_from_integral ht' hu' hX hs hm1 hc hi''
    obtain ⟨mg,b⟩ := mark_pair_envelope ht' hu'
    apply pair_transfer_provided ht' (by positivity : 0<L*(t:ℝ)/8) mg (by norm_num : (0:ℝ)≤2) b
      ((W (by decide) (by norm_num) (by norm_num)).trans E5) _ (windowBundle_formula ht hu .difference) P X hX hc
    exact (get (.window .difference)).trans E5

#print axioms rational_certificate
end Work2.W8
