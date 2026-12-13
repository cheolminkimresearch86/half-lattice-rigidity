module

public import Work2.W8IntensityWitness
public import Work2.W8TripleCriterion
public import Work2.W8CentralCertificate
public import Work2.W8DensityCertificate
public import Work2.W8VarianceCertificate

@[expose] public section

/-! One joint finite family of absolute-coordinate strict Schwartz tests, with one common
positive tolerance. Its components are selected before the probability law is chosen. -/
noncomputable section
open MeasureTheory Set Classical SchwartzMap
namespace Work2.W8
open Model Quantitative

structure StrictProbe where
  order : ℕ
  positiveOrder : 0<order
  order_le_four : order≤4
  test : SchwartzMap (Coordinates order) ℂ
  strict : StrictTest test

private structure Entry extends StrictProbe where
  tolerance : ℝ
  positiveTolerance : 0<tolerance

private def commonTolerance : List Entry → ℝ
  | [] => 1
  | e::es => min e.tolerance (commonTolerance es)

private theorem commonTolerance_pos (es : List Entry) : 0<commonTolerance es := by
  induction es with
  | nil => norm_num [commonTolerance]
  | cons e es ih => exact lt_min e.positiveTolerance ih

private theorem commonTolerance_le {e : Entry} {es : List Entry} (he : e∈es) :
    commonTolerance es ≤ e.tolerance := by
  induction es with
  | nil => simp at he
  | cons f fs ih =>
    rcases List.mem_cons.mp he with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

private def momentEntry (i : Fin 4) : Entry where
  order := i.val+1
  positiveOrder := by omega
  order_le_four := by omega
  test := cellTensor cellMajorant i.val
  strict := strict_cellTensor _ cellMajorant_band _ (by
    have hi : (i.val:ℝ)<4 := by exact_mod_cast i.isLt
    push_cast;linarith)
  tolerance := 1
  positiveTolerance := zero_lt_one

/-- The tests may be counted with repetitions. The family is independent of the law and process. -/
theorem finite_seven_bounds {Ω : Type*} [MeasurableSpace Ω] {t : ℝ} (ht : 0<t) (hu : t≤1/16) :
    ∃ T : List StrictProbe, T.length=17 ∧ ∃ ε : ℝ, 0<ε ∧
      ∀ (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω→Config),
      Measurable X → Stationary P X → LocalMoment P X 4 →
      (∀ q ∈ T, factorialTestDiscrepancy P X q.test ≤ ε) → SevenBounds P X t ht := by
  classical
  let L := Lscale t
  let h₀ := t/(5120*(Rscale t)^2)
  have hL : 0<L := by dsimp [L,Lscale]; positivity
  have h₀p : 0<h₀ := by dsimp [h₀,Rscale,Lscale];positivity
  obtain ⟨F₃,hF₃,H₃⟩ := finite_triple_witness h₀p
  obtain ⟨F₄,hF₄,H₄⟩ := central_finite_test ht hu
  obtain ⟨F₅,hF₅,H₅⟩ := finite_density_variance (Ω:=Ω) ht hu
  obtain ⟨V,HV⟩ := finite_weighted_variance (Ω:=Ω) ht hu
  obtain ⟨F₇,hF₇,H₇⟩ := finite_difference_mean (Ω:=Ω) ht hu
  let q₁ : Entry := ⟨⟨1,by decide, by decide,intensityWitness,intensityWitness_strict⟩,t^2/400,by positivity⟩
  let q₃ : Entry := ⟨⟨3,by decide, by decide,F₃,hF₃⟩,h₀/2,by positivity⟩
  let q₄ : Entry := ⟨⟨2,by decide, by decide,F₄,hF₄⟩,t/200,by positivity⟩
  let q₅ : Entry := ⟨⟨2,by decide, by decide,F₅,hF₅⟩,L^2*t^2/200/3,by positivity⟩
  let q₆ : Entry := ⟨⟨2,by decide, by decide,V.meanTest,V.meanStrict⟩,
    pairCutoffBudget t L (Cutoffs.innerPolynomial t ht)/3,by unfold pairCutoffBudget;positivity⟩
  let q₇ : Entry := ⟨⟨2,by decide, by decide,F₇,hF₇⟩,L*t/8/3,by positivity⟩
  let diag (d : PairDiagram) : Entry := ⟨⟨d.arity,by cases d <;> decide,by cases d <;> decide,
    V.squareTest d,V.squareStrict d⟩,diagramCutoffBudget t L/3,by unfold diagramCutoffBudget;positivity⟩
  let es := [q₁,q₃,q₄,q₅,q₆,q₇] ++ List.ofFn momentEntry ++ Finset.univ.toList.map diag
  refine ⟨es.map Entry.toStrictProbe,?_,commonTolerance es,commonTolerance_pos _,?_⟩
  · have hcard : Fintype.card PairDiagram=7 := by decide
    simp [es,hcard]
  intro P _ X hX hs hm hagree
  have get (e : Entry) (he : e∈es) : factorialTestDiscrepancy P X e.test ≤ e.tolerance :=
    (hagree _ (List.mem_map.mpr ⟨e,he,rfl⟩)).trans (commonTolerance_le he)
  have hi := get q₁ (by simp [es])
  change factorialTestDiscrepancy P X intensityWitness ≤ t^2/400 at hi
  rw [intensityWitness_discrepancy hX hs (hm.lower hX (by decide))] at hi
  have hi' : |(processIntensity P X).toReal-1|≤t/400 := hi.trans (by nlinarith [mul_le_mul_of_nonneg_left (show t≤1 by linarith) ht.le])
  have hi'' : |(processIntensity P X).toReal-1|≤t/100 := hi'.trans (by linarith)
  have hc : UnitCellL4 P X := by
    apply unitCellL4_of_tensorTolerance hX hs hm
    intro i
    apply get (momentEntry i)
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  refine ⟨hi'',hc,H₃ hX hs (hm.lower hX (by decide)) hc (get q₃ (by simp [es])),
    H₄ hX hs (hm.lower hX (by decide)) (get q₄ (by simp [es])) hi',
    H₅ P X hX hs (hm.lower hX (by decide)) hc hi (get q₅ (by simp [es])),
    HV P X hX hc ⟨get q₆ (by simp [es]),?_⟩,
    H₇ P X hX hs (hm.lower hX (by decide)) hc hi'' (get q₇ (by simp [es]))⟩
  intro d
  apply get (diag d)
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨d,by simp,rfl⟩

#print axioms finite_seven_bounds
end Work2.W8
