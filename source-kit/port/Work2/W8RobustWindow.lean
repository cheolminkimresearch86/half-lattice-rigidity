module

public import Work2.W8RobustParity
public import Work2.W8AnchorRaw

@[expose] public section

/-! Measurability of the two local window events and the defect-probability
bound from the stationary factorial anchor measure. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Work2.W8
open Model

def closedWindow (R : ℝ) := Icc (-R) R

def badWindowSet (R : ℝ) (B : Set ℝ) : Set (ℝ × Coordinates 1) :=
  {p | p.1 ∈ closedWindow R ∧ p.1+p.2 0 ∈ closedWindow R ∧ p.2 0 ∈ B}

private theorem measurable_badWindowSet (R : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (badWindowSet R B) := by
  let g : ℝ × Coordinates 1 → ℝ := fun z => z.2 0
  have hg : Measurable g := (measurable_pi_apply 0).comp measurable_snd
  change MeasurableSet ((Prod.fst ⁻¹' Icc (-R) R) ∩
    (((fun z : ℝ × Coordinates 1 => z.1+g z) ⁻¹' Icc (-R) R) ∩ (g ⁻¹' B)))
  exact (measurable_fst measurableSet_Icc).inter (((measurable_fst.add hg) measurableSet_Icc).inter (hg hB))

def badWindow (R : ℝ) (B : Set ℝ) : Set Model.Config :=
  {C | ∃ l : Fin 2 ↪ C.Label, anchorChart (fun i => (l i).1) ∈ badWindowSet R B}

theorem measurable_badWindow (R : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (badWindow R B) := by
  classical
  have hb := measurable_badWindowSet R hB
  have he : badWindow R B = {C : Config | C.sampleAnchor 1 false (badWindowSet R B) ≠ 0} := by
    ext C
    simp only [badWindow, Set.mem_setOf_eq, C.sampleAnchor_apply 1 false hb]
    simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, ENNReal.tsum_eq_zero, not_forall]
    exact exists_congr fun l => by by_cases h : anchorChart (fun i => (l i).1) ∈ badWindowSet R B <;> simp [h,Set.indicator]
  rw [he]
  exact ((Measure.measurable_coe hb).comp (Config.measurable_sampleAnchor 1 false)) ((measurableSet_singleton (0:ℝ≥0∞)).compl)

theorem measurable_closeHalf (δ : ℝ) : MeasurableSet {u | closeHalf δ u} := by
  simp only [closeHalf,Set.setOf_exists]
  exact MeasurableSet.iUnion fun k => (isOpen_lt ((continuous_id.sub (continuous_const : Continuous (fun _ : ℝ => (k:ℝ)/2))).abs) continuous_const).measurableSet

def closeInteger (δ u : ℝ) : Prop := ∃ k : ℤ, |u-(k:ℝ)| < δ

theorem measurable_closeInteger (δ : ℝ) : MeasurableSet {u | closeInteger δ u} := by
  simp only [closeInteger,Set.setOf_exists]
  exact MeasurableSet.iUnion fun k => (isOpen_lt ((continuous_id.sub (continuous_const : Continuous (fun _ : ℝ => (k:ℝ)))).abs) continuous_const).measurableSet

def localGood (R δ : ℝ) := (badWindow R {u | closeHalf δ u}ᶜ)ᶜ
def localAligned (R δ : ℝ) := (badWindow R {u | closeInteger δ u}ᶜ)ᶜ

theorem measurable_localGood (R δ : ℝ) : MeasurableSet (localGood R δ) :=
  (measurable_badWindow R (measurable_closeHalf δ).compl).compl

theorem measurable_localAligned (R δ : ℝ) : MeasurableSet (localAligned R δ) :=
  (measurable_badWindow R (measurable_closeInteger δ).compl).compl

/-- The environment probability of any defective pair is bounded by the
expected number of defective ordered pairs anchored anywhere in the window. -/
theorem bad_window_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Config} (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {M R : ℝ} (hRM : 2*R ≤ M) {B : Set ℝ} (hB : MeasurableSet B) :
    P (X ⁻¹' badWindow R B) ≤ ENNReal.ofReal (2*R) *
      factorialPairReduced P X (B ∩ Icc (-M) M) := by
  classical
  let F := (fun v : Coordinates 1 => v 0) ⁻¹' (B ∩ Icc (-M) M)
  let K := closedWindow R ×ˢ F
  have hf : MeasurableSet F := (measurable_pi_apply 0) (hB.inter measurableSet_Icc)
  have hk : MeasurableSet K := measurableSet_Icc.prod hf
  letI := tupleAnchorLaw_finiteOnCompacts hX 1 false hm
  letI : IsFiniteMeasureOnCompacts (factorialReduced P X 1) := finiteOnCompacts_unitSlice _
  have hE := hX (measurable_badWindow R hB)
  calc
    _ = ∫⁻ ω, (X ⁻¹' badWindow R B).indicator (fun _ => (1:ℝ≥0∞)) ω ∂P := by
      rw [lintegral_indicator hE]; simp
    _ ≤ ∫⁻ ω, (X ω).sampleAnchor 1 false K ∂P := by
      apply lintegral_mono
      intro ω
      by_cases hω : X ω ∈ badWindow R B
      · obtain ⟨l,hl⟩ := hω
        rw [Set.indicator_of_mem (show ω ∈ X ⁻¹' badWindow R B from ⟨l,hl⟩)]
        change (1:ℝ≥0∞) ≤ (X ω).sampleAnchor 1 false K
        rw [Config.sampleAnchor_apply _ _ _ hk]
        simp only [Bool.false_eq_true,↓reduceIte]
        have he : anchorChart (fun i => (l i).1) ∈ K := by
          rcases hl with ⟨h0,h1,hgap⟩
          exact ⟨h0,hgap,by
            change -M ≤ (l 1).1-(l 0).1 ∧ (l 1).1-(l 0).1 ≤ M
            change -R ≤ (l 0).1 ∧ (l 0).1 ≤ R at h0
            change -R ≤ (l 0).1+((l 1).1-(l 0).1) ∧ (l 0).1+((l 1).1-(l 0).1) ≤ R at h1
            constructor <;> linarith [h0.1,h0.2,h1.1,h1.2]⟩
        exact (show (1:ℝ≥0∞)=K.indicator 1 (anchorChart (fun i => (l i).1)) by simp [he]).trans_le
          (ENNReal.le_tsum (f:=fun l : Fin 2 ↪ (X ω).Label => K.indicator 1 (anchorChart (fun i => (l i).1))) l)
      · rw [Set.indicator_of_notMem (show ω ∉ X ⁻¹' badWindow R B from hω)]
        exact zero_le
    _ = factorialAnchorLaw P X 1 K := (tupleAnchorLaw_apply hX _ _ hk).symm
    _ = _ := by
      rw [factorialAnchorLaw_eq_prod hX hs 1 hm,Measure.prod_prod, factorialPairReduced,
        Measure.map_apply (measurable_pi_apply 0) (hB.inter measurableSet_Icc)]
      simp only [closedWindow,Real.volume_Icc,sub_neg_eq_add,two_mul,F]

#print axioms measurable_localGood
#print axioms measurable_localAligned
#print axioms bad_window_probability
end Work2.W8
