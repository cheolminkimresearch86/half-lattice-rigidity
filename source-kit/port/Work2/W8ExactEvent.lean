module

public import Work2.W8ExactWindows
public import Work2.ConditionalCollision
public import Work2.UnitEvent

@[expose] public section

/-! Conditioning in the printed proof. No ergodicity is required. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace Work2.W8
open Windows Model

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Config}

def unitEvent (X : Ω → Config) := {ω | (X ω).UnitSupported}

theorem measurable_unitEvent (hX : Measurable X) : MeasurableSet (unitEvent X) :=
  Config.measurableSet_unitSupported.preimage hX

theorem stationary_cond_of_invariant (hX : Measurable X) (hs : Stationary P X)
    {A : Set Config} (ha : MeasurableSet A)
    (hinv : ∀ t C, (C.translate t ∈ A) ↔ C ∈ A) :
    Stationary (cond P (X ⁻¹' A)) X := by
  intro t
  let T := fun ω => (X ω).translate t
  have hT : Measurable T := (Config.measurable_translate t).comp hX
  have hp : T ⁻¹' A = X ⁻¹' A := Set.ext fun ω => hinv t (X ω)
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul _ hT.aemeasurable, Measure.map_smul _ hX.aemeasurable]
  change _ • (P.restrict (X ⁻¹' A)).map T = _
  rw [← hp, ← Measure.restrict_map hT ha, hp, ← Measure.restrict_map hX ha, show P.map T = P.map X from hs t]

theorem stationary_unitEvent (hX : Measurable X) (hs : Stationary P X) :
    Stationary (cond P (unitEvent X)) X :=
  stationary_cond_of_invariant hX hs Config.measurableSet_unitSupported
    (fun t C => Config.unitSupported_translate C t)

theorem stationary_unitEvent_compl (hX : Measurable X) (hs : Stationary P X) :
    Stationary (cond P (unitEvent X)ᶜ) X :=
  stationary_cond_of_invariant hX hs Config.measurableSet_unitSupported.compl
    (fun t C => not_congr (Config.unitSupported_translate C t))

theorem localMoment_cond {E : Set Ω} (hp : P E ≠ 0) {k : ℕ} (h : LocalMoment P X k) :
    LocalMoment (cond P E) X k := fun a b =>
  ((h a b).restrict (s := E)).smul_measure (ENNReal.inv_ne_top.mpr hp)

variable {Q : Measure (ℤ → ℕ)} [IsProbabilityMeasure Q] {c : ℝ}

private theorem window_memLp (Y : ℕ → (ℤ → ℕ) → ℝ) (hY : ∀ i, MemLp (Y i) 2 Q) (m : ℕ) :
    MemLp (centeredWindow Y m) 2 Q := by
  change MemLp (fun N => (∑ i ∈ Finset.range (2*m), Y i N)/(m:ℝ)) 2 Q
  simpa [div_eq_inv_mul] using
    (memLp_finsetSum (Finset.range (2*m)) (fun i _ => hY i)).const_mul (m:ℝ)⁻¹

theorem restricted_window_limits (hY : ∀ i, MemLp (centeredOccupation i) 2 Q)
    (hcov : PairCovarianceFormula Q c) {E : Set (ℤ → ℕ)} (hE : MeasurableSet E) :
    Tendsto (fun m => ∫ N in E, zZero m N ∂Q) atTop (𝓝 (Q.real E)) ∧
    Tendsto (fun m => ∫ N in E, (zZero m N)^2 ∂Q) atTop (𝓝 (Q.real E)) := by
  let W := centeredWindow centeredOccupation
  have hW (m : ℕ) : MemLp (W m) 2 Q := window_memLp _ hY m
  have hij (i j : ℕ) := (hY i).integrable_mul (hY j)
  have h2 (m : ℕ) : Integrable (fun N => W m N ^ 2) Q := (hW m).integrable_sq
  have hfull : Tendsto (fun m => ∫ N, W m N ^ 2 ∂Q) atTop (𝓝 0) :=
    centeredWindow_mean_square_tendsto _ _ _ hij hcov
  have hr2 : Tendsto (fun m => ∫ N in E, W m N ^ 2 ∂Q) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
      (fun m => integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun _ => sq_nonneg _)) (h2 m)) hfull
  have hr1 : Tendsto (fun m => ∫ N in E, W m N ∂Q) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq, sub_zero]
    apply squeeze_zero (fun _ => abs_nonneg _) _ (by simpa using! (Real.continuous_sqrt.tendsto 0).comp hr2)
    intro m
    have hvar := variance_nonneg (E.indicator (W m)) Q
    rw [variance_eq_sub ((hW m).indicator hE.nullMeasurableSet), integral_indicator hE] at hvar
    have hh : (fun N => (E.indicator (W m) N)^2) = E.indicator (fun N => W m N ^ 2) := by
      ext N; by_cases hn : N ∈ E <;> simp [hn]
    simp only [Pi.pow_apply] at hvar
    rw [hh, integral_indicator hE] at hvar
    exact Real.abs_le_sqrt (by linarith)
  have hsum := hr1.add_const (Q.real E)
  simp only [zero_add] at hsum
  constructor
  · apply hsum.congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    have heq (N : ℤ → ℕ) : zZero m N = W m N + 1 := by
      have h := zZero_sub_one m (by omega) N
      change _ = W m N at h; linarith
    simp_rw [heq]
    rw [integral_add ((hW m).integrable one_le_two).restrict (integrable_const _),
      setIntegral_const, smul_eq_mul, mul_one]
  · have hl := (hr2.add (hr1.const_mul 2)).add_const (Q.real E)
    simp only [mul_zero, add_zero, zero_add] at hl
    apply hl.congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    have heq (N : ℤ → ℕ) : zZero m N ^ 2 = W m N ^ 2 + 2 * W m N + 1 := by
      have h := zZero_sub_one m (by omega) N
      change _ = W m N at h; rw [← h]; ring
    have hi := ((hW m).integrable one_le_two).restrict (s := E)
    simp_rw [heq]
    have hi' : Integrable (fun N => W m N ^ 2 + 2 * W m N) (Q.restrict E) := (h2 m).restrict.add (hi.const_mul 2)
    rw [integral_add hi' (integrable_const _),
      integral_add (h2 m).restrict (hi.const_mul 2), integral_const_mul,
      setIntegral_const, smul_eq_mul, mul_one]

/-- Printed inequality (17), using the phase at frequency one. -/
theorem parity_lower_printed (hY : ∀ i, MemLp (centeredOccupation i) 2 Q)
    (hcov : PairCovarianceFormula Q c) : Q.real (vacant 1 ∪ vacant 0) ≤ 2*c := by
  let E := vacant 1 ∪ vacant 0
  have hE : MeasurableSet E := (measurableSet_vacant 1).union (measurableSet_vacant 0)
  have hij (i j : ℕ) := (hY i).integrable_mul (hY j)
  apply le_of_tendsto_of_tendsto (restricted_window_limits hY hcov hE).2 (zOne_second_limit hij hcov)
  apply Eventually.of_forall
  intro m
  have hmark : Integrable (fun N => (zOne m N)^2) Q := by
    simp only [zOne_centered]
    exact (window_memLp _ (fun i => (hY i).const_mul ((-1:ℝ)^i)) m).integrable_sq
  calc
    _ = ∫ N in E, (zOne m N)^2 ∂Q := by
      apply setIntegral_congr_fun hE
      intro N hn
      change zZero m N ^ 2 = zOne m N ^ 2
      rw [← zOne_abs_on_event m hn, sq_abs]
    _ ≤ _ := integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun _ => sq_nonneg _)) hmark

#print axioms stationary_unitEvent
#print axioms restricted_window_limits
#print axioms parity_lower_printed
end Work2.W8
