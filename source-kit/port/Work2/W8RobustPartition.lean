module

public import Work2.W8RobustTripleMass
public import Work2.W8NearCorrelation
public import Work2.W8NearTail
public import Work2.W8AlignmentUpper

@[expose] public section

/-! Full near-pair count partition into outside, aligned, mixed and
bad windows. Finite-mass arguments justify passage to real numbers. -/
noncomputable section
open MeasureTheory Set Classical
open scoped ENNReal
namespace Work2.W8
open Model Quantitative QuantWindows
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω→Config}

def positiveTripleMass (P : Measure Ω) (X : Ω→Config) :=
  ∫⁻ u, ENNReal.ofReal (tripleS (u 0) (u 1)) ∂factorialReduced P X 2

theorem positiveTripleMass_ne_top (hX : Measurable X) (hc : UnitCellL4 P X) : positiveTripleMass P X≠∞ := by
  have H := integrable_tripleS_reduced hX hc
  unfold positiveTripleMass
  apply ne_of_lt
  apply (lintegral_mono fun u : Coordinates 2 => ENNReal.ofReal_le_ofReal (le_abs_self (tripleS (u 0) (u 1)))).trans_lt
  simpa only [Real.norm_eq_abs] using! (hasFiniteIntegral_iff_norm _).1 H.2

private theorem mean_inside_mixed (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 3)
    {R L δ : ℝ} (hR : 0<R) (hL : 0<L) (hδ : 0<δ) (hd : δ≤1/16) :
    (∫⁻ ω in X ⁻¹' (localGood R δ \ localAligned R δ), ENNReal.ofReal (1/L)*nearWindowMass (X ω) R δ (windowWeight L) ∂P)
      ≤ ENNReal.ofReal (5120*R^2)*positiveTripleMass P X := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h := mixed_window_expectation hX hs hm hR hδ hd (windowWeight L) (windowWeight_meas L) (windowWeight_le_one L)
  apply (mul_le_mul_right h _).trans
  change _ ≤ ENNReal.ofReal (5120*R^2)*_
  rw [←mul_assoc,←mul_assoc]
  apply mul_le_mul_left
  have hv : (∫⁻ x,windowWeight L x)=ENNReal.ofReal (L*(∫ s, v s)) := by
    have hI := ofReal_integral_eq_lintegral_ofReal (v_integrable.comp_div hL.ne') (ae_of_all _ fun x => v_nonneg (x/L))
    rw [Measure.integral_comp_div,abs_of_pos hL,smul_eq_mul] at hI
    exact hI.symm
  have hV : (∫ s,v s)≤16 := by simpa only [abs_of_nonneg (v_nonneg _)] using! integral_abs_v_le
  rw [hv,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : (1/L*(320*R^2))*(L*(∫ s,v s)) = (320*R^2)*(∫ s,v s) := by field_simp <;> ring
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hV (show 0≤320*R^2 by positivity)]

theorem near_partition (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 3)
    (hc : UnitCellL4 P X) {M R L δ : ℝ} (hR : 0<R) (hRM : 2*R≤M) (hL : 1≤L)
    (hp : 0<δ) (hd : δ≤1/16) :
    (∫⁻ ω, nearPairMass (X ω) L δ ∂P).toReal ≤
    (∫⁻ ω in alignmentEvent X R δ, ENNReal.ofReal (1/L)*nearWindowMass (X ω) R δ (windowWeight L) ∂P).toReal +
    5120*R^2*(positiveTripleMass P X).toReal + 1200*Real.sqrt (2*R*(factorialPairReduced P X).real (defectSet M δ)) +
    2*(windowTail L R).toReal*(factorialPairReduced P X).real (Ioo (-δ) δ) := by
  let I ω := ENNReal.ofReal (1/L)*nearWindowMass (X ω) R δ (windowWeight L)
  let E := alignmentEvent X R δ
  let G := X ⁻¹' localGood R δ
  let g (u : ℝ) : ℝ≥0∞ := if |u|<δ then 1 else 0
  let κ := factorialPairReduced P X
  let D := κ (defectSet M δ)
  let A := κ (Ioo (-δ) δ)
  let Z := positiveTripleMass P X
  let O := fun ω => outsidePairMass (X ω) L R g
  let Tv := windowTail L R
  have hm2 := hm.lower hX (by decide : 2≤3)
  letI := finiteOnCompacts_factorialPairReduced hX hm2
  have hLp : 0<L := by linarith
  have mE : MeasurableSet E := hX (measurable_localAligned R δ)
  have mG : MeasurableSet G := hX (measurable_localGood R δ)
  have mg : Measurable g := measurable_const.ite (measurableSet_lt continuous_abs.measurable measurable_const) measurable_const
  have mO : Measurable O := by
    apply measurable_const.mul
    refine (Measure.measurable_lintegral ?_).comp ((Config.measurable_sampleAnchor 1 false).comp hX)
    have m0 : Measurable (fun z : ℝ×Coordinates 1 => z.1) := measurable_fst
    have m1 : Measurable (fun z : ℝ×Coordinates 1 => z.2 0) := (measurable_pi_apply 0).comp measurable_snd
    have mx : Measurable (fun z : ℝ×Coordinates 1 => |z.1+z.2 0|) := continuous_abs.measurable.comp (m0.add m1)
    exact (((((windowWeight_meas L).comp m0).mul ((windowWeight_meas L).comp (m0.add m1))).mul (mg.comp m1)).ite
      ((measurableSet_lt measurable_const (continuous_abs.measurable.comp m0)).union (measurableSet_lt measurable_const mx)) measurable_const)
  have hmI (ω) : I ω ≤ nearPairMass (X ω) L δ := nearWindowMass_le_full _ _ _ _
  have hb : (∫⁻ ω in Gᶜ,I ω ∂P) ≤ 1200*(ENNReal.ofReal (2*R)*D)^(1/2:ℝ) := by
    apply (lintegral_mono hmI).trans
    apply (nearPairMass_on_event hX hc hL (by linarith : δ≤1) mG.compl).trans
    apply mul_le_mul_right
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    have h := bad_window_probability hX hs hm2 hRM (measurable_closeHalf δ).compl
    simpa only [G,localGood,←preimage_compl,compl_compl,D,κ,defectSet] using! h
  have hmixed : (∫⁻ ω in G \ E,I ω ∂P) ≤ ENNReal.ofReal (5120*R^2)*Z :=
    mean_inside_mixed hX hs hm hR hLp hp hd
  have hout : (∫⁻ ω, O ω ∂P)≤2*Tv*A := by
    have hn : g = (Ioo (-δ) δ).indicator 1 := by funext u; by_cases h : |u|<δ <;> simp_all [g,abs_lt,Set.indicator]
    have h := outsidePairMass_mean_le hX hs hm2 hLp R mg
    change (∫⁻ ω,O ω ∂P)≤2*Tv*∫⁻ u,g u ∂κ at h
    rwa [hn,lintegral_indicator_one measurableSet_Ioo] at h
  have hull : E ∪ (G \ E) ∪ Gᶜ = univ := by ext z; simp only [mem_union,mem_diff,mem_compl_iff,mem_univ,iff_true];tauto
  have hi : (∫⁻ ω, I ω ∂P) ≤ (∫⁻ ω in E,I ω ∂P)+ENNReal.ofReal (5120*R^2)*Z+1200*(ENNReal.ofReal (2*R)*D)^(1/2:ℝ) := by
    calc
      _ = ∫⁻ ω in E ∪ (G \ E) ∪ Gᶜ,I ω ∂P := by rw [hull,Measure.restrict_univ]
      _ ≤ _ := (lintegral_union_le I _ _).trans (add_le_add ((lintegral_union_le I _ _).trans (add_le_add_right hmixed _)) hb)
  have hall : (∫⁻ ω,nearPairMass (X ω) L δ ∂P) ≤ (∫⁻ ω in E,I ω ∂P)+ENNReal.ofReal (5120*R^2)*Z+
        1200*(ENNReal.ofReal (2*R)*D)^(1/2:ℝ)+2*Tv*A := by
    calc
      _ = ∫⁻ ω,I ω+O ω ∂P := lintegral_congr fun ω=>nearPairMass_window_split (X ω) L R δ
      _ = _ := lintegral_add_right' I mO.aemeasurable
      _ ≤ _ := add_le_add hi hout
  have zi : Z≠∞ := positiveTripleMass_ne_top hX hc
  have ai : A≠∞ := measure_Ioo_lt_top.ne
  have di : D≠∞ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (inter_subset_right (s:={u|¬closeHalf δ u})))
  have ti : Tv≠∞ := by
    dsimp [Tv,windowTail]
    rw [←ofReal_integral_eq_lintegral_ofReal v_integrable.integrableOn (ae_of_all _ fun s => v_nonneg s)]
    exact ENNReal.ofReal_ne_top
  have ei : (∫⁻ ω in E,I ω ∂P)≠∞ := by
    have h := (lintegral_mono (μ:=P.restrict E) hmI).trans (nearPairMass_on_event hX hc hL (by linarith : δ≤1) mE)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))) h
  have e' : ENNReal.ofReal (5120*R^2)*Z≠∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top zi
  have b' : 1200*(ENNReal.ofReal (2*R)*D)^(1/2:ℝ)≠∞ := ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top di))
  have t' : 2*Tv*A≠∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ti) ai
  have k1 := ENNReal.add_ne_top.mpr ⟨ei,e'⟩
  have k2 := ENNReal.add_ne_top.mpr ⟨k1,b'⟩
  apply (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨k2,t'⟩) hall).trans_eq
  rw [ENNReal.toReal_add k2 t',ENNReal.toReal_add k1 b',ENNReal.toReal_add ei e']
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤5120*R^2),
    ←ENNReal.toReal_rpow,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤2*R),←Real.sqrt_eq_rpow]
  norm_num [I,E,Z,D,A,Tv,κ,measureReal_def]

#print axioms positiveTripleMass_ne_top
#print axioms near_partition
end Work2.W8
