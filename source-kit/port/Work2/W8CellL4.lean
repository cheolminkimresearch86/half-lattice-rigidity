module

public import Work2.W8CellMoment
public import Work2.FirstMatching

@[expose] public section

/-! The local L4 estimate from finitely many genuine strict tensor tests. -/
noncomputable section
open MeasureTheory Set Classical
open scoped ENNReal
namespace Work2.W8
open Model

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Config}

/-- Four explicit Schwartz tests. Unit intensity or a one-point test supplies order one. -/
def CellTensorTolerance (P : Measure Ω) (X : Ω → Config) : Prop :=
  ∀ n : Fin 4, ‖(∫ ω, (X ω).factorialSum (cellTensor cellMajorant n.val) ∂P) -
      ∫ x : Coordinates (n.val+1), cellTensor cellMajorant n.val x * (sineDensity x : ℂ)‖ ≤ 1

private theorem centered_fourth (hX : Measurable X) (hst : Stationary P X) (hm : LocalMoment P X 4)
    (h : CellTensorTolerance P X) : (∫ ω, ((X ω).realCount centeredCell)^4 ∂P) ≤ 625 := by
  let V (n : ℕ) (ω : Ω) := tensorValue n (X ω)
  have hV (n : ℕ) (hn : n < 4) : Integrable (V n) P := integrable_tensorValue hX hst n (hm.lower hX (by omega))
  have hub (n : ℕ) (hn : n < 4) : (∫ ω, V n ω ∂P) ≤ (16/5:ℝ)^(n+1)+1 := by
    have he := h ⟨n,hn⟩
    have hi := integrable_factorial_of_stationary hX hst (Nat.zero_lt_succ n) (hm.lower hX (by omega)) (cellTensor cellMajorant n)
    have hv : (∫ ω, V n ω ∂P) = (∫ ω, (X ω).factorialSum (cellTensor cellMajorant n) ∂P).re := integral_re hi
    rw [hv]
    have hh := (Complex.re_le_norm _).trans he
    rw [Complex.sub_re] at hh
    linarith [tensorReference_upper n]
  have hhi : Integrable (fun ω => ((X ω).realCount centeredCell)^4) P :=
    (localMoment_iff_bounded hX 4).mp hm _ measurableSet_Ico (isCompact_Icc.isBounded.subset Ico_subset_Icc_self)
  have hi : Integrable (fun ω => V 3 ω+6*V 2 ω+7*V 1 ω+V 0 ω) P :=
    (((hV 3 (by decide)).add ((hV 2 (by decide)).const_mul 6)).add ((hV 1 (by decide)).const_mul 7)).add (hV 0 (by decide))
  have hbound := integral_mono_ae hhi hi (by
    filter_upwards [ae_summable_factorials_of_stationary hX hst (hm.lower hX (by decide))] with ω hω
    rw [realCount_centered,count_four_decomposition]
    have hv (n : ℕ) := factorialCount_le_tensorValue (X ω) n (hω _ (cellTensor cellMajorant n))
    have h0 := hv 0
    simp only [zero_add,Nat.descFactorial_one] at h0
    dsimp only [V]
    linarith [hv 3,hv 2,hv 1])
  have hA : Integrable (fun ω => V 3 ω + 6 * V 2 ω) P := (hV 3 (by decide)).add ((hV 2 (by decide)).const_mul 6)
  have hB : Integrable (fun ω => V 3 ω + 6 * V 2 ω + 7 * V 1 ω) P := hA.add ((hV 1 (by decide)).const_mul 7)
  rw [integral_add hB (hV 0 (by decide)), integral_add hA ((hV 1 (by decide)).const_mul 7),
    integral_add (hV 3 (by decide)) ((hV 2 (by decide)).const_mul 6),integral_const_mul,integral_const_mul] at hbound
  linarith [hub 0 (by decide),hub 1 (by decide),hub 2 (by decide),hub 3 (by decide)]

theorem unitCellL4_of_tensorTolerance (hX : Measurable X) (hst : Stationary P X) (hm : LocalMoment P X 4)
    (h : CellTensorTolerance P X) : UnitCellL4 P X := by
  let f (C : Config) := C.realCount centeredCell
  have hf : Measurable f := Config.measurable_realCount measurableSet_Ico
  have hi : Integrable (fun ω => (f (X ω))^4) P :=
    (localMoment_iff_bounded hX 4).mp hm _ measurableSet_Ico (isCompact_Icc.isBounded.subset Ico_subset_Icc_self)
  have E : eLpNorm (fun ω => f (X ω)) 4 P ≤ 5 := by
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 4)).mp
    have eq := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := fun ω => f (X ω)) (p := (4:NNReal)) (by norm_num) (hf.comp hX).aestronglyMeasurable
    change eLpNorm (fun ω => f (X ω)) 4 P ^ (4:ℝ) = (∫⁻ ω, ‖f (X ω)‖ₑ ^(4:ℝ) ∂P) at eq
    rw [eq]
    norm_num only [ENNReal.rpow_ofNat]
    have ee (ω : Ω) : ‖f (X ω)‖ₑ^4 = ENNReal.ofReal ((f (X ω))^4) := by
      have hf0 : 0 ≤ f (X ω) := ENNReal.toReal_nonneg
      rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg hf0,ENNReal.ofReal_pow hf0]
    simp_rw [ee]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => pow_nonneg ENNReal.toReal_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal (centered_fourth hX hst hm h)).trans (by norm_num)
  intro x
  let t : ℝ := -x-1/2
  have ht : Measurable (fun ω => (X ω).translate t) := (Config.measurable_translate _).comp hX
  have eq := congrArg (fun μ => eLpNorm f 4 μ) (hst t)
  change eLpNorm f 4 (P.map (fun ω => (X ω).translate t)) = eLpNorm f 4 (P.map X) at eq
  rw [eLpNorm_map_measure hf.aestronglyMeasurable ht.aemeasurable, eLpNorm_map_measure hf.aestronglyMeasurable hX.aemeasurable] at eq
  have es : (fun y : ℝ => y+t) ⁻¹' centeredCell = Ico x (x+1) := by
    ext y
    change (-(1/2:ℝ) ≤ y+t ∧ y+t < 1/2) ↔ _
    simp only [mem_Ico,t]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  have ep (ω : Ω) : f ((X ω).translate t) = (X ω).realCount (Ico x (x+1)) := by
    unfold f Config.realCount
    rw [Config.count_translate,es]
  simpa only [Function.comp_apply,Function.comp_def,ep] using! eq.le.trans E

theorem unitCellL4_of_matches (hX : Measurable X) (hst : Stationary P X) (hu : UnitIntensity P X)
    (hm : LocalMoment P X 4) (h₂ : Matches P X 2) (h₃ : Matches P X 3) (h₄ : Matches P X 4) :
    UnitCellL4 P X := by
  apply unitCellL4_of_tensorTolerance hX hst hm
  intro n
  have hstrict : StrictTest (cellTensor cellMajorant n.val) := strict_cellTensor _ cellMajorant_band _ (by
    have H : (n.val:ℝ)<4 := by exact_mod_cast n.isLt
    push_cast;linarith)
  have H : Matches P X (n.val+1) := by
    fin_cases n
    · exact matches_one_of_unit_intensity hX hu
    · exact h₂
    · exact h₃
    · exact h₄
  rw [H _ hstrict,sub_self,norm_zero]
  norm_num

#print axioms unitCellL4_of_tensorTolerance
#print axioms unitCellL4_of_matches
end Work2.W8
