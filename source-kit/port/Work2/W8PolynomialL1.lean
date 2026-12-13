module

public import Work2.W8AbsoluteCells
public import Work2.W8QuantTransfer
public import Work2.W8QuantWindows
public import Work2.CardinalLimit

@[expose] public section

/-! Absolute integration of the unsmoothed weighted statistics under the unit-cell fourth moment bound. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Work2.W8
open Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Config}

/-- A summable envelope on integer cells at every fixed positive physical scale. -/
theorem scaled_window_envelope {L : ℝ} (hL : 0<L) :
    ∃ W : ℤ → ℝ, Summable W ∧ (∀ j, 0≤W j) ∧
      ∀ (j : ℤ) x, x ∈ Ico (j:ℝ) (j+1) → |QuantWindows.v (x/L)|≤W j := by
  let C := (2+16*L)^2
  let W := fun j : ℤ => C*(1/(1+|(j:ℝ)/2|)^2)
  refine ⟨W,summable_cardinalMajorant.mul_left C,fun j => by dsimp [W,C];positivity,?_⟩
  intro j x hx
  let u := x/L/16
  have hs := abs_sineKernel_mul_argument_le u
  rw [abs_mul,abs_of_pos Real.pi_pos] at hs
  have hu : |u| = |x|/(16*L) := by dsimp [u];rw [abs_div,abs_div,abs_of_pos hL];norm_num;ring
  rw [hu] at hs
  have hh : |sineKernel u| * |x| ≤ 16*L := by
    have h₀ : |sineKernel u| * |x|/(16*L) ≤ 1 :=
      (show |sineKernel u| * |x|/(16*L) ≤ |sineKernel u| * (Real.pi*(|x|/(16*L))) by
        have hb := mul_le_mul_of_nonneg_right (Real.two_le_pi) (by positivity : 0≤|x|/(16*L))
        have hc := mul_le_mul_of_nonneg_left hb (abs_nonneg (sineKernel u))
        have hn : 0 ≤ |sineKernel u| * (|x|/(16*L)) := by positivity
        rw [mul_div_assoc]; linarith).trans hs
    simpa using! (div_le_iff₀ (by positivity : 0<16*L)).mp h₀
  have hd : |(j:ℝ)| ≤ |x|+1 := by
    have h := abs_add_le x ((j:ℝ)-x)
    have hz : |(j:ℝ)-x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
    rw [add_sub_cancel] at h
    linarith
  have hb : 1+|(j:ℝ)/2| ≤ 2+|x| := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith [abs_nonneg x]
  have ht : |sineKernel u| * (1+|(j:ℝ)/2|) ≤ 2+16*L := by
    apply (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
    nlinarith [abs_sineKernel_le_one u]
  have hv := (QuantWindows.v_le_numerator (x/L)).trans (QuantWindows.numerator_le_sineSq (x/L))
  change QuantWindows.v (x/L) ≤ (sineKernel u)^2 at hv
  rw [abs_of_nonneg (QuantWindows.v_nonneg _)]
  apply hv.trans
  change (sineKernel u)^2 ≤ C*(1/(1+|(j:ℝ)/2|)^2)
  rw [←mul_div_assoc,mul_one]
  apply (le_div_iff₀ (by positivity)).2
  simpa only [mul_pow, sq_abs, C] using! pow_le_pow_left₀ (by positivity) ht 2

theorem integrable_product_windows {n : ℕ} (hn : 0<n) (h₄ : n≤4)
    (hX : Measurable X) (hc : UnitCellL4 P X) {g : Coordinates n → ℝ} (hg : Measurable g)
    {L : ℝ} (hL : 0<L) (hB : ∀ x, |g x| ≤ ∏ i, QuantWindows.v (x i/L)) :
    Integrable g (absoluteLaw P X n) := by
  obtain ⟨W,hW,hW₀,hw⟩ := scaled_window_envelope hL
  let A := fun i => ENNReal.ofReal (W i)
  have hsum : (∑' i, A i) ≠ ∞ := by
    change (∑' i, ENNReal.ofReal (W i)) ≠ ∞
    rw [←ENNReal.ofReal_tsum_of_nonneg hW₀ hW];exact ENNReal.ofReal_ne_top
  have H (j : Fin n → ℤ) (x : Coordinates n) (hx : x∈unitCube j) : ‖g x‖ₑ ≤ ∏ i,A (j i) := by
    rw [← ofReal_norm_eq_enorm,Real.norm_eq_abs]
    calc
      _ ≤ ENNReal.ofReal (∏ i,W (j i)) := by
        apply ENNReal.ofReal_le_ofReal
        apply (hB x).trans
        apply Finset.prod_le_prod₀ (fun i _ => QuantWindows.v_nonneg _) _
        intro i _
        exact (le_abs_self _).trans (hw _ _ (hx i))
      _ = _ := ENNReal.ofReal_prod_of_nonneg (fun i _ => hW₀ _)
  refine ⟨hg.aestronglyMeasurable,(absolute_envelope_bound hn h₄ hX hc H).trans_lt ?_⟩
  rw [tsum_tensor_weights n (fun _ i => A i)]
  simpa using! ENNReal.mul_lt_top (ENNReal.pow_lt_top hsum.lt_top) (ENNReal.pow_lt_top (by norm_num : (5:ℝ≥0∞)<⊤))

theorem weightedEdge_bound {L a b : ℝ} {f : ℝ → ℝ} (h : ∀ x, |f x|≤1) :
    |weightedEdge QuantWindows.v f L a b| ≤ QuantWindows.v (a/L)*QuantWindows.v (b/L) := by
  rw [weightedEdge,abs_mul,abs_of_nonneg (mul_nonneg (QuantWindows.v_nonneg _) (QuantWindows.v_nonneg _))]
  exact mul_le_of_le_one_right (mul_nonneg (QuantWindows.v_nonneg _) (QuantWindows.v_nonneg _)) (h _)

theorem weightedDiagram_bound (d : PairDiagram) (L : ℝ) {f : ℝ → ℝ} (h : ∀ x, |f x|≤1)
    (x : Coordinates d.arity) : |weightedDiagram d QuantWindows.v f L x| ≤ ∏ i, QuantWindows.v (x i/L) := by
  unfold weightedDiagram
  rw [abs_mul]
  apply (mul_le_mul (weightedEdge_bound h) (weightedEdge_bound h) (abs_nonneg _)
    (mul_nonneg (QuantWindows.v_nonneg _) (QuantWindows.v_nonneg _))).trans
  let V := fun i => QuantWindows.v (x i/L)
  have hV (i) : 0 ≤ V i := QuantWindows.v_nonneg _
  have h1 (i) : V i ≤ 1 := QuantWindows.v_le_one _
  change V (d.slots 0)*V (d.slots 1)*(V (d.slots 2)*V (d.slots 3)) ≤ ∏ i, V i
  cases d
  case disjoint =>
    rw [Fin.prod_univ_four]; change V 0*V 1*(V 2*V 3) ≤ _; apply le_of_eq;ring
  case sameStarts =>
    rw [Fin.prod_univ_three]
    change V 0*V 1*(V 0*V 2) ≤ _
    exact (show _ = (V 0*V 1*V 2)*V 0 by ring).le.trans
      (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hV _) (hV _)) (hV _)) (h1 _))
  case startEnd =>
    rw [Fin.prod_univ_three]
    change V 0*V 1*(V 2*V 0) ≤ _
    exact (show _ = (V 0*V 1*V 2)*V 0 by ring).le.trans
      (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hV _) (hV _)) (hV _)) (h1 _))
  case endStart =>
    rw [Fin.prod_univ_three]
    change V 0*V 1*(V 1*V 2) ≤ _
    exact (show _ = (V 0*V 1*V 2)*V 1 by ring).le.trans
      (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hV _) (hV _)) (hV _)) (h1 _))
  case sameEnds =>
    rw [Fin.prod_univ_three]
    change V 0*V 1*(V 2*V 1) ≤ _
    exact (show _ = (V 0*V 1*V 2)*V 1 by ring).le.trans
      (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hV _) (hV _)) (hV _)) (h1 _))
  case parallel | reversed =>
    rw [Fin.prod_univ_two]
    first | change V 0*V 1*(V 0*V 1) ≤ _ | change V 0*V 1*(V 1*V 0) ≤ _
    apply mul_le_of_le_one_right (mul_nonneg (hV _) (hV _))
    exact (mul_le_of_le_one_right (hV _) (h1 _)).trans (h1 _)

#print axioms integrable_product_windows
#print axioms weightedDiagram_bound
end Work2.W8
