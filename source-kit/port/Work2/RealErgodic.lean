module

public import Work2.UnitEvent
public import Work2.ErgodicConclusion
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-! Connect the ergodic scalar step to the original real-translation action.
Only the two analytic identities (the pair kernel and zero triangle expectation)
are supplied in the reduction theorem. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Work2.Windows
namespace Work2.Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

/-- Ergodicity of the configuration law for the full real action, using
invariance modulo null sets for each translation and its zero-one property. -/
def RealErgodic (P : Measure Ω) (X : Ω → Config) : Prop :=
  ∀ A : Set Config, MeasurableSet A →
    (∀ t : ℝ, (fun C : Config => C.translate t) ⁻¹' A =ᵐ[P.map X] A) →
    (P.map X) A = 0 ∨ (P.map X) A = 1

theorem parity_zero_one (hX : Measurable X) (he : RealErgodic P X)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) :
    (occupationLaw P X).real (vacant 1 ∪ vacant 0) = 0 ∨
      (occupationLaw P X).real (vacant 1 ∪ vacant 0) = 1 := by
  let A := {C : Config | C.UnitSupported}
  have hA : MeasurableSet A := Config.measurableSet_unitSupported
  have hE := (measurableSet_vacant 1).union (measurableSet_vacant 0)
  have hinv (t : ℝ) : (fun C : Config => C.translate t) ⁻¹' A = A := by
    ext C
    exact Config.unitSupported_translate C t
  have h := he A hA (fun t => by rw [hinv t])
  have hmass : (occupationLaw P X) (vacant 1 ∪ vacant 0) = (P.map X) A := by
    rw [occupationLaw, Measure.map_apply (Config.measurable_occupation.comp hX) hE,
      Measure.map_apply hX hA]
    apply measure_congr
    filter_upwards [hl] with ω hω
    exact (Config.unitSupported_iff_vacant (X ω) hω).symm
  rcases h with h | h <;> simp [Measure.real, hmass, h]

theorem occupation_memLp_two [IsProbabilityMeasure P] (hX : Measurable X)
    (hm : LocalMoment P X 3) (i : ℤ) :
    MemLp (fun N : ℤ → ℕ => (N i : ℝ)) 2 (occupationLaw P X) := by
  have hf : Measurable (fun N : ℤ → ℕ => (N i : ℝ)) := (measurable_of_countable fun n : ℕ => (n:ℝ)).comp (measurable_pi_apply i)
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
  apply (occupationLaw_moment hX hm i).mono' (hf.pow_const 2).aestronglyMeasurable
  apply ae_of_all
  intro N
  rw [Real.norm_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos (N i) with hz|hp
  · simp [hz]
  · have hp' : (1:ℝ) ≤ N i := by exact_mod_cast hp
    exact pow_le_pow_right₀ hp' (by norm_num : 2 ≤ 3)

theorem occupationLaw_probability [IsProbabilityMeasure P] (hX : Measurable X) :
    IsProbabilityMeasure (occupationLaw P X) :=
  (Measure.isProbabilityMeasure_map_iff (Config.measurable_occupation.comp hX).aemeasurable).mpr inferInstance

theorem occupation_centered_mean [IsProbabilityMeasure P] (hX : Measurable X)
    (hu : UnitIntensity P X) (hm : LocalMoment P X 3)
    (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported) (j : ℕ) :
    (∫ N, centeredOccupation j N ∂occupationLaw P X) = 0 := by
  letI := occupationLaw_probability hX (P := P)
  have hi := (occupation_memLp_two hX hm (j:ℤ)).integrable one_le_two
  rw [show centeredOccupation j = fun N : ℤ → ℕ => (N (j:ℤ):ℝ)-1/2 by rfl,
    integral_sub hi (integrable_const _), integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hf : Measurable (fun N : ℤ → ℕ => (N (j:ℤ) : ℝ)) := (measurable_of_countable fun n : ℕ => (n:ℝ)).comp (measurable_pi_apply (j:ℤ))
  rw [occupationLaw, integral_map (Config.measurable_occupation.comp hX).aemeasurable hf.aestronglyMeasurable]
  exact sub_eq_zero.mpr (occupation_mean hu hl (j:ℤ))

theorem real_ergodic_reduction [IsProbabilityMeasure P] (hX : Measurable X)
    (hs : Stationary P X) (he : RealErgodic P X) (hu : UnitIntensity P X)
    (hm : LocalMoment P X 3) (hl : ∀ᵐ ω ∂P, (X ω).LatticeSupported)
    (c : ℝ) (hcov : PairCovarianceFormula (occupationLaw P X) c)
    (hz : HasSum (Work2.triangleTerm (occupationLaw P X)) 0) :
    ∀ᵐ ω ∂P, (X ω).Simple := by
  let Q := occupationLaw P X
  letI : IsProbabilityMeasure Q := occupationLaw_probability hX
  have hL (j : ℕ) : MemLp (centeredOccupation j) 2 Q :=
    (occupation_memLp_two hX hm (j:ℤ)).sub (memLp_const _)
  have hmean := occupation_centered_mean hX hu hm hl
  have hc := Work2.ae_confinement_of_triangle Q (occupationLaw_invariant hX hs) hz
    (occupationLaw_moment hX hm)
  have hb := ergodic_simplicity_of_pair_and_confinement Q c
    (fun i j => (hL i).integrable_mul (hL j)) ((hL 0).integrable one_le_two)
    ((hL 1).integrable one_le_two) (hmean 0) (hmean 1) hcov (hc.mono fun _ h => h.2)
    (parity_zero_one hX he hl)
  have ha := ae_of_ae_map (Config.measurable_occupation.comp hX).aemeasurable hb
  filter_upwards [hl, ha] with ω h h'
  exact (Config.simple_iff_occupation _ h).mpr h'

end Work2.Model
