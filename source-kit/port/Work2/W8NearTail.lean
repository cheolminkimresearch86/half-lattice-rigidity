module

public import Work2.W8NearMoment
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section

noncomputable section
open Set MeasureTheory Classical
open scoped ENNReal
namespace Work2.W8
open Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

/-- Nonnegative scalar-gap Campbell identity, with the gap integral outside. -/
theorem mean_scalarPairKernel (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ ω, ∫⁻ z : ℝ × Coordinates 1, G (z.1,z.2 0) ∂(X ω).sampleAnchor 1 false ∂P) =
      ∫⁻ u, ∫⁻ t, G (t,u) ∂volume ∂factorialPairReduced P X := by
  let M (z : ℝ × Coordinates 1) := G (z.1,z.2 0)
  have hM : Measurable M := hG.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  have hK : Measurable (fun ω => (X ω).sampleAnchor 1 false) := (Config.measurable_sampleAnchor _ _).comp hX
  letI := tupleAnchorLaw_finiteOnCompacts hX 1 false hm
  letI : IsFiniteMeasureOnCompacts (factorialReduced P X 1) := finiteOnCompacts_unitSlice _
  calc
    _ = ∫⁻ z, M z ∂factorialAnchorLaw P X 1 := (Measure.lintegral_bind hK.aemeasurable hM.aemeasurable).symm
    _ = ∫⁻ u : Coordinates 1, ∫⁻ t, M (t,u) ∂volume ∂factorialReduced P X 1 := by
      rw [factorialAnchorLaw_eq_prod hX hs 1 hm,lintegral_prod_symm _ hM.aemeasurable]
    _ = _ := by
      rw [factorialPairReduced, lintegral_map hG.lintegral_prod_left' (measurable_pi_apply 0)]

def windowedPairMass (C : Config) (L : ℝ) (g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (1/L) * ∫⁻ z, windowWeight L z.1 * windowWeight L (z.1+z.2 0) * g (z.2 0) ∂C.sampleAnchor 1 false

theorem mean_windowedPairMass (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    (L : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, windowedPairMass (X ω) L g ∂P) =
      ENNReal.ofReal (1/L) * ∫⁻ u, (∫⁻ t, windowWeight L t * windowWeight L (t+u))*g u ∂factorialPairReduced P X := by
  let G (p : ℝ × ℝ) := windowWeight L p.1 * windowWeight L (p.1+p.2) * g p.2
  have hG : Measurable G := (((windowWeight_meas L).comp measurable_fst).mul
    ((windowWeight_meas L).comp (measurable_fst.add measurable_snd))).mul (hg.comp measurable_snd)
  let M (z : ℝ×Coordinates 1) := G (z.1,z.2 0)
  have hM : Measurable M := hG.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  have hK : Measurable (fun ω => (X ω).sampleAnchor 1 false) := (Config.measurable_sampleAnchor _ _).comp hX
  change (∫⁻ ω, ENNReal.ofReal (1/L)*(∫⁻ z, M z ∂(X ω).sampleAnchor 1 false) ∂P) = _
  have hA : Measurable (fun ω => ∫⁻ z, M z ∂(X ω).sampleAnchor 1 false) := (Measure.measurable_lintegral hM).comp hK
  rw [lintegral_const_mul _ hA]
  congr 1
  refine (mean_scalarPairKernel hX hs hm hG).trans ?_
  apply lintegral_congr
  intro u
  have ha : Measurable (fun t : ℝ => windowWeight L t * windowWeight L (t+u)) :=
    (windowWeight_meas L).mul ((windowWeight_meas L).comp (measurable_id.add_const u))
  exact lintegral_mul_const (g u) ha

theorem nearPairMass_as_windowed (C : Config) (L δ : ℝ) :
    nearPairMass C L δ = windowedPairMass C L (fun u => if |u|<δ then 1 else 0) := by
  unfold nearPairMass windowedPairMass
  congr 1
  apply lintegral_congr
  intro z
  by_cases h : |z.2 0|<δ <;> simp [nearKernel,h]

def outsideKernel (L R : ℝ) (g : ℝ → ℝ≥0∞) (p : ℝ × ℝ) : ℝ≥0∞ :=
  if R < |p.1| ∨ R < |p.1+p.2| then windowWeight L p.1*windowWeight L (p.1+p.2)*g p.2 else 0

def outsidePairMass (C : Config) (L R : ℝ) (g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (1/L)*∫⁻ z : ℝ×Coordinates 1, outsideKernel L R g (z.1,z.2 0) ∂C.sampleAnchor 1 false

def windowTail (L R : ℝ) : ℝ≥0∞ := ∫⁻ s in {s : ℝ | R/L < |s|}, ENNReal.ofReal (QuantWindows.v s)

private theorem scaled_tail (L R : ℝ) (hL : 0<L) :
    ENNReal.ofReal (1/L) * (∫⁻ x, (if R < |x| then windowWeight L x else 0)) = windowTail L R := by
  let A := {s : ℝ | R/L < |s|}
  have mA : MeasurableSet A := measurableSet_lt measurable_const continuous_abs.measurable
  let v := A.indicator QuantWindows.v
  have hi : Integrable v := QuantWindows.v_integrable.indicator mA
  have hn (s : ℝ) : 0 ≤ v s := by by_cases h : s∈A <;> simp [v,h,QuantWindows.v_nonneg]
  have he (x : ℝ) : (if R < |x| then windowWeight L x else 0) = ENNReal.ofReal (v (x/L)) := by
    have h : x/L ∈ A ↔ R < |x| := by
      change R/L < |x/L| ↔ _
      rw [abs_div,abs_of_pos hL,div_lt_div_iff_of_pos_right hL]
    by_cases hx : R < |x| <;> simp [hx,v,Set.indicator,h,windowWeight]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.comp_div hL.ne') (ae_of_all _ fun _ => hn _),
    Measure.integral_comp_div v L,abs_of_pos hL]
  have hg : windowTail L R = ENNReal.ofReal (∫ s,v s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
    rw [windowTail,← lintegral_indicator mA]
    apply lintegral_congr
    intro s
    by_cases hc : s∈A <;> simp [v,hc,Set.indicator]
  rw [hg,← ENNReal.ofReal_mul (by positivity),smul_eq_mul]
  congr 1
  field_simp [hL.ne']

theorem outsidePairMass_mean_le (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {L : ℝ} (hL : 0<L) (R : ℝ) {g : ℝ→ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, outsidePairMass (X ω) L R g ∂P) ≤
      2 * windowTail L R * ∫⁻ u, g u ∂factorialPairReduced P X := by
  let T (x : ℝ) := if R < |x| then windowWeight L x else 0
  have mT : Measurable T := (windowWeight_meas _).ite (measurableSet_lt measurable_const continuous_abs.measurable) measurable_const
  have mG : Measurable (outsideKernel L R g) := (((windowWeight_meas L).comp measurable_fst).mul
      ((windowWeight_meas L).comp (measurable_fst.add measurable_snd)) |>.mul (hg.comp measurable_snd) |>.ite
      ((measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_fst)).union
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_fst.add measurable_snd)))) measurable_const)
  let M (z : ℝ×Coordinates 1) := outsideKernel L R g (z.1,z.2 0)
  have mM : Measurable M := mG.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  have hK : Measurable (fun ω => (X ω).sampleAnchor 1 false) := (Config.measurable_sampleAnchor _ _).comp hX
  have H (x u : ℝ) : outsideKernel L R g (x,u) ≤ (T x + T (x+u))*g u := by
    apply le_trans _ (le_rfl : (T x + T (x+u))*g u ≤ _)
    by_cases hx : R < |x|
    · simp only [outsideKernel,hx,true_or,↓reduceIte]
      apply mul_le_mul_left
      exact (mul_le_of_le_one_right' (windowWeight_le_one _ _)).trans (by simp [T,hx])
    · by_cases hy : R < |x+u|
      · simp only [outsideKernel,hx,hy,false_or,↓reduceIte,T,zero_add]
        apply mul_le_mul_left
        exact mul_le_of_le_one_left' (windowWeight_le_one _ _)
      · simp [outsideKernel,hx,hy]
  change (∫⁻ ω, ENNReal.ofReal (1/L)*(∫⁻ z, M z ∂(X ω).sampleAnchor 1 false) ∂P) ≤ _
  have hA : Measurable (fun ω => ∫⁻ z, M z ∂(X ω).sampleAnchor 1 false) := (Measure.measurable_lintegral mM).comp hK
  rw [lintegral_const_mul _ hA]
  change ENNReal.ofReal (1/L) * (∫⁻ ω, ∫⁻ z : ℝ × Coordinates 1, outsideKernel L R g (z.1,z.2 0) ∂(X ω).sampleAnchor 1 false ∂P) ≤ _
  rw [mean_scalarPairKernel hX hs hm mG]
  calc
    _ ≤ ENNReal.ofReal (1/L) * (∫⁻ u, ∫⁻ x, (T x+T (x+u))*g u ∂volume ∂factorialPairReduced P X) :=
      mul_le_mul_right (lintegral_mono fun u => lintegral_mono fun x => H x u) _
    _ = ENNReal.ofReal (1/L)*((2*(∫⁻ x,T x))*(∫⁻ u,g u ∂factorialPairReduced P X)) := by
      congr 1
      have he (u : ℝ) : (∫⁻ x, (T x+T (x+u))*g u) = (2*(∫⁻ x,T x))*g u := by
        have hsum : Measurable (fun x => T x + T (x+u)) := mT.add (mT.comp (measurable_id.add_const u))
        rw [lintegral_mul_const (g u) hsum,lintegral_add_left mT,
          lintegral_add_right_eq_self T u, two_mul]
      simp_rw [he]
      exact lintegral_const_mul _ hg
    _ = _ := by
      rw [← scaled_tail L R hL]
      change ENNReal.ofReal (1/L) * (2*(∫⁻ x,T x)*_) = _
      ring

theorem nearPairMass_window_split (C : Config) (L R δ : ℝ) :
    nearPairMass C L δ = ENNReal.ofReal (1/L) * nearWindowMass C R δ (windowWeight L) +
      outsidePairMass C L R (fun u => if |u|<δ then 1 else 0) := by
  rw [nearPairMass, outsidePairMass,← mul_add, nearWindowMass,
    tsum_subtype (nearPairsIn C R δ) (fun l : Fin 2 ↪ C.Label => windowWeight L (l 0).1 * windowWeight L (l 1).1)]
  simp only [Config.sampleAnchor,Bool.false_eq_true,↓reduceIte,lintegral_sum_measure,lintegral_dirac]
  rw [← ENNReal.tsum_add]
  congr 1
  apply tsum_congr
  intro l
  have mem : l ∈ nearPairsIn C R δ ↔ |(l 0).1| ≤ R ∧ |(l 1).1| ≤ R ∧ |(l 1).1-(l 0).1|<δ := by
    simp only [nearPairsIn,Set.mem_setOf_eq,closedWindow,Set.mem_Icc,abs_le,abs_sub_comm (l 1).1 (l 0).1]
  by_cases a : |(l 0).1| ≤ R <;> by_cases b : |(l 1).1| ≤ R <;> by_cases d : |(l 1).1-(l 0).1|<δ <;>
    simp [nearKernel,outsideKernel,anchorChart,Set.indicator,mem,a,b,d,lt_iff_not_ge]

theorem outsidePairMass_on_event (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {L : ℝ} (hL : 0<L) (R : ℝ) {g : ℝ→ℝ≥0∞} (hg : Measurable g) (E : Set Ω) :
    (∫⁻ ω in E, outsidePairMass (X ω) L R g ∂P) ≤ 2 * windowTail L R * ∫⁻ u, g u ∂factorialPairReduced P X :=
  (setLIntegral_le_lintegral _ _).trans (outsidePairMass_mean_le hX hs hm hL R hg)

theorem windowTail_toReal (L R : ℝ) :
    (windowTail L R).toReal = ∫ s in {s : ℝ | R/L < |s|}, QuantWindows.v s := by
  rw [windowTail,← ofReal_integral_eq_lintegral_ofReal QuantWindows.v_integrable.integrableOn
    (ae_of_all _ fun s => QuantWindows.v_nonneg s),ENNReal.toReal_ofReal (integral_nonneg QuantWindows.v_nonneg)]

#print axioms nearPairMass_window_split
#print axioms outsidePairMass_on_event
#print axioms mean_scalarPairKernel
#print axioms mean_windowedPairMass
#print axioms outsidePairMass_mean_le
end Work2.W8
