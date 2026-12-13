module

public import Work2.W8CellBounds
public import Work2.W8AnchorTest
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

/-! Absolute factorial coordinate cubes for the finite accuracy certificate. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Work2.W8
open Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

def absoluteSample (n : ℕ) (C : Config) : Measure (Coordinates n) :=
  Measure.sum (fun l : Fin n ↪ C.Label => Measure.dirac (fun i => (l i).1))

theorem absoluteSample_apply (n : ℕ) (C : Config) {s : Set (Coordinates n)} (hs : MeasurableSet s) :
    absoluteSample n C s = ∑' l : Fin n ↪ C.Label, s.indicator 1 (fun i => (l i).1) := by
  simp only [absoluteSample, Measure.sum_apply _ hs, Measure.dirac_apply' _ hs, Pi.one_def]

theorem absoluteSample_measurable (n : ℕ) : Measurable (absoluteSample n) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [absoluteSample_apply _ _ hs]
  exact Config.measurable_injective_sum id measurable_id (measurable_const.indicator hs)

def absoluteLaw (P : Measure Ω) (X : Ω → Config) (n : ℕ) : Measure (Coordinates n) :=
  P.bind (absoluteSample n ∘ X)

theorem absoluteLaw_integral {n : ℕ} (hX : Measurable X) {g : Coordinates n → ℂ}
    (h : Integrable g (absoluteLaw P X n)) :
    (∫ x, g x ∂absoluteLaw P X n) = ∫ ω, (X ω).factorialSum g ∂P := by
  have hm := (absoluteSample_measurable n).comp hX
  rw [absoluteLaw, integral_randomMeasure hm h]
  apply integral_congr_ae
  filter_upwards [ae_integrable_randomMeasure hm h] with ω hw
  change Integrable g (absoluteSample n (X ω)) at hw
  change (∫ x, g x ∂absoluteSample n (X ω)) = _
  rw [absoluteSample] at hw ⊢
  rw [integral_sum_measure hw]
  simp only [integral_dirac,Config.factorialSum]

def unitCube {n : ℕ} (j : Fin n → ℤ) : Set (Coordinates n) :=
  {x | ∀ i, x i ∈ Ico (j i:ℝ) (j i+1)}

theorem unitCube_measurable {n : ℕ} (j : Fin n → ℤ) : MeasurableSet (unitCube j) := by
  unfold unitCube
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ico

theorem tsum_tensor_weights {L : Type*} (n : ℕ) (w : Fin n → L → ℝ≥0∞) :
    (∑' l : Fin n → L, ∏ i, w i (l i)) = ∏ i, ∑' a, w i a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←(Fin.consEquiv (fun _ : Fin (n+1) => L)).tsum_eq,ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      ENNReal.tsum_mul_left,ih,ENNReal.tsum_mul_right]

theorem sample_cube_le {n : ℕ} (C : Config) (j : Fin n → ℤ) :
    absoluteSample n C (unitCube j) ≤ ∏ i, C.count (Ico (j i:ℝ) (j i+1)) := by
  classical
  let w (i : Fin n) (l : C.Label) := (Ico (j i:ℝ) (j i+1)).indicator (fun _ => (1:ℝ≥0∞)) l.1
  have H (l : Fin n → C.Label) : (unitCube j).indicator 1 (fun i => (l i).1) ≤ ∏ i, w i (l i) := by
    by_cases h : (fun i => (l i).1) ∈ unitCube j
    · simp [indicator_of_mem h,w,indicator_of_mem (h _)]
    · simp [indicator_of_notMem h]
  rw [absoluteSample_apply n C (unitCube_measurable j)]
  simp_rw [C.count_eq_labelSum]
  calc
    _ ≤ ∑' l : Fin n ↪ C.Label, ∏ i, w i (l i) := ENNReal.tsum_le_tsum (fun l => H l)
    _ ≤ ∑' l : Fin n → C.Label, ∏ i, w i (l i) := ENNReal.tsum_comp_le_tsum_of_injective DFunLike.coe_injective (fun l : Fin n → C.Label => ∏ i, w i (l i))
    _ = _ := tsum_tensor_weights n w

theorem absolute_cube_mass [IsProbabilityMeasure P] {n : ℕ} (hn : 0<n) (h₄ : n≤4)
    (hX : Measurable X) (hc : UnitCellL4 P X) (j : Fin n → ℤ) :
    absoluteLaw P X n (unitCube j) ≤ (5:ℝ≥0∞)^n := by
  let A (i : Fin n) := Ico (j i:ℝ) (j i+1)
  let N (i : Fin n) (ω : Ω) := (X ω).count (A i)
  let R (i : Fin n) (ω : Ω) := (X ω).realCount (A i)
  have hN (i : Fin n) : Measurable (N i) := (Config.measurable_count measurableSet_Ico).comp hX
  have hR (i : Fin n) : Measurable (R i) := (Config.measurable_realCount measurableSet_Ico).comp hX
  have he (i : Fin n) (ω : Ω) : ‖R i ω‖ₑ = N i ω := by
    dsimp only [R,N,Config.realCount]
    rw [←ofReal_norm_eq_enorm,Real.norm_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal]
    rw [←Config.countingMeasure_apply _ measurableSet_Ico]; exact measure_Ico_lt_top.ne
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : (∑ _i : Fin n, (1/(n:ℝ))) = 1 := by simp [nsmul_eq_mul,hn']
  have H := ENNReal.lintegral_prod_norm_pow_le (μ:=P) (s:=Finset.univ)
    (f:=fun i ω => (N i ω)^(n:ℝ)) (fun i _ => ((hN i).pow_const _).aemeasurable)
    hp (fun i _ => by positivity)
  have hpow (i : Fin n) (ω : Ω) : ((N i ω) ^ (n:ℝ)) ^ (1/(n:ℝ)) = N i ω := by
    rw [←ENNReal.rpow_mul]; simp [hn']
  simp_rw [hpow] at H
  rw [absoluteLaw,Measure.bind_apply (unitCube_measurable j) ((absoluteSample_measurable n).comp hX).aemeasurable]
  apply (lintegral_mono (fun ω => sample_cube_le (X ω) j)).trans
  refine H.trans ?_
  calc
    _ = ∏ i, eLpNorm (R i) (n:ℝ≥0∞) P := by
      apply Finset.prod_congr rfl
      intro i _
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hn.ne') (by simp) (hR i).aestronglyMeasurable]
      simp only [ENNReal.toReal_natCast,he]
    _ ≤ ∏ _i : Fin n, (5:ℝ≥0∞) := by
      apply Finset.prod_le_prod
      intro i _
      exact (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast h₄ : (n:ℝ≥0∞)≤4)).trans (hc _)
    _ = _ := by simp

theorem unitCube_partition {n : ℕ} : (⋃ j : Fin n → ℤ, unitCube j) = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨fun i => ⌊x i⌋,fun i => ⟨Int.floor_le _,Int.lt_floor_add_one _⟩⟩

theorem unitCube_disjoint {n : ℕ} : Pairwise (fun i j : Fin n → ℤ => Disjoint (unitCube i) (unitCube j)) := by
  intro i j h
  rw [Set.disjoint_left]
  intro x hi hj
  apply h
  funext k
  exact (Int.floor_eq_iff.mpr (hi k)).symm.trans (Int.floor_eq_iff.mpr (hj k))

/-- The estimate applies in particular to the difference between a polynomial-band test and its smooth cutoff. -/
theorem cube_envelope_bound {E : Type*} [NormedAddCommGroup E] {n : ℕ} {μ : Measure (Coordinates n)}
    {B : ℝ≥0∞} (hcell : ∀ j, μ (unitCube j) ≤ B) {g : Coordinates n → E}
    {W : (Fin n → ℤ) → ℝ≥0∞} (hg : ∀ j x, x ∈ unitCube j → ‖g x‖ₑ ≤ W j) :
    (∫⁻ x, ‖g x‖ₑ ∂μ) ≤ (∑' j,W j)*B := by
  have h := lintegral_iUnion (μ:=μ) unitCube_measurable unitCube_disjoint (fun x => ‖g x‖ₑ)
  rw [unitCube_partition,Measure.restrict_univ] at h
  rw [h, ←ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro j
  calc
    _ ≤ ∫⁻ _ in unitCube j, W j ∂μ := setLIntegral_mono' (unitCube_measurable j) (hg j)
    _ ≤ _ := by rw [setLIntegral_const];exact mul_le_mul_right (hcell j) _

theorem absolute_envelope_bound {E : Type*} [NormedAddCommGroup E] [IsProbabilityMeasure P] {n : ℕ} (hn : 0<n) (h₄ : n≤4)
    (hX : Measurable X) (hc : UnitCellL4 P X) {g : Coordinates n → E}
    {W : (Fin n → ℤ) → ℝ≥0∞} (hg : ∀ j x, x ∈ unitCube j → ‖g x‖ₑ ≤ W j) :
    (∫⁻ x, ‖g x‖ₑ ∂absoluteLaw P X n) ≤ (∑' j, W j)*(5:ℝ≥0∞)^n :=
  cube_envelope_bound (absolute_cube_mass hn h₄ hX hc) hg

#print axioms absolute_cube_mass
#print axioms absolute_envelope_bound
end Work2.W8
