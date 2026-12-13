module

public import W15MomentPrime
public import W15MomentConstants
public import W14CellShift
public import W14CellIntegral

@[expose] public section

/-! Transfer an explicit eighth-moment estimate on the wide interval
to every required physical polynomial weight on the ordinary interval. -/
open Set MeasureTheory
open scoped ENNReal FourierTransform ComplexConjugate
namespace Work2.Arithmetic.CountBridge
set_option maxHeartbeats 1600000

theorem hard_eighth_log {T : ℝ} (hT : (3:ℝ)^8 ≤ T) : 8≤Real.log T := by
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<3^8) hT
  rw [Real.log_pow] at hl
  have h3 : 1≤Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  norm_num at hl
  linarith

theorem broad_center_cell (h : normalizedCounting) {a T D : ℝ} (ha : 1≤a)
    (ht : 2≤T) (hD : 0≤D) {r : ℕ} (hr : 1≤r) (hr' : r≤8)
    (hM : (∫⁻ s in Ioc (T/4) (4*T), (centeredPhysicalMajorant h 8 a s)^8) ≤
      ENNReal.ofReal T * ENNReal.ofReal D) :
    (∫⁻ s in Ioc T (2*T), ((scaledPhysicalCell h a s 0).card : ℝ≥0∞)^r) ≤
      ENNReal.ofReal T * (ENNReal.ofReal (4+D))^r := by
  let d := ((0:ℤ)+1/2:ℝ)/a
  let Z := centeredPhysicalMajorant h 8 a
  have hd : 0≤d ∧ d≤1 := by
    unfold d
    constructor
    · positivity
    · rw [div_le_iff₀ (by linarith)]
      norm_num
      linarith
  have heq : (fun s : ℝ => s+d) ⁻¹' Ioc (T+d) (2*T+d) = Ioc T (2*T) := by ext s;simp
  have hsub : Ioc (T+d) (2*T+d) ⊆ Ioc (T/4) (4*T) := by
    intro s hs
    exact ⟨by linarith [hs.1,hd.1],by linarith [hs.2,hd.2]⟩
  have hx (z : ℝ≥0∞) : z^r ≤ 1+z^8 := by
    by_cases hz : z≤1
    · exact (pow_le_one₀ zero_le hz).trans (le_add_right le_rfl)
    · exact (pow_le_pow_right' (le_of_not_ge hz) hr').trans (le_add_left le_rfl)
  calc
    _ ≤ ∫⁻ s in Ioc T (2*T), (Z (s+d))^r :=
      lintegral_mono fun s => pow_le_pow_left' (physical_cell_le_shifted_majorant h (by decide : 0<8) ha s 0) r
    _ = ∫⁻ s in Ioc (T+d) (2*T+d), (Z s)^r := by
      rw [←heq]
      exact (measurePreserving_add_right (volume : Measure ℝ) d).setLIntegral_comp_preimage
        measurableSet_Ioc ((measurable_centeredPhysicalMajorant h (by decide : 0<8) a).pow_const r)
    _ ≤ ∫⁻ s in Ioc (T/4) (4*T), (Z s)^r := lintegral_mono_set hsub
    _ ≤ ∫⁻ s in Ioc (T/4) (4*T), (1+Z s^8) := lintegral_mono fun s => hx _
    _ = ENNReal.ofReal (4*T-T/4) + ∫⁻ s in Ioc (T/4) (4*T), (Z s)^8 := by
      rw [lintegral_add_left measurable_const];simp [Real.volume_Ioc]
    _ ≤ ENNReal.ofReal T * ENNReal.ofReal 4 + ENNReal.ofReal T * ENNReal.ofReal D := by
      apply add_le_add _ hM
      rw [←ENNReal.ofReal_mul (by linarith : 0≤T)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ _ := by
      rw [←mul_add,←ENNReal.ofReal_add (by norm_num) hD]
      apply mul_le_mul_right
      apply le_self_pow₀ _ (by omega : r≠0)
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)

theorem hard_moment_transfer (rh : RiemannHypothesis) {r : ℕ} (hr : 1≤r) (hr' : r≤8)
    {T : ℝ} (hT : (3:ℝ)^8 ≤ T)
    (hM : (∫⁻ s in Ioc (T/4) (4*T),
      (ENNReal.ofReal ‖physicalZeroStatistic (actual_normalizedCounting rh) (momentMajorant 8 (by decide)) s T‖)^8)
        ≤ ENNReal.ofReal T * ENNReal.ofReal (broadEighthQ:ℝ)) :
    physicalMeanWeight (actual_normalizedCounting rh) r T ≤ (momentBoundQ:ℝ)^r := by
  have hlog := hard_eighth_log hT
  have hpi : 2*Real.pi ≤ Real.log T := by linarith [Real.pi_lt_four]
  have ha : 1≤Real.log T/(2*Real.pi) := (le_div_iff₀ (by positivity)).2 (by simpa using hpi)
  have ht : 2≤T := by linarith
  have hD : 0≤(broadEighthQ:ℝ) := by exact_mod_cast broadEighthQ_nonneg
  have hZ := broad_center_cell (actual_normalizedCounting rh) ha ht hD hr hr'
  simp_rw [centeredPhysicalMajorant_eq_norm _ (by linarith : 0<Real.log T) 8 (by decide)] at hZ
  have hcell := actual_shifted_cell_moment rh hr ha ht (by linarith)
    (by positivity : 0≤4+(broadEighthQ:ℝ)) (hZ hM)
  have h1 := finite_physical_weight _ (show 0<r by omega) (by positivity) (by linarith : 1<T) hpi hcell
  apply h1.trans
  unfold momentBoundQ
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  have he : (r.factorial:ℝ) ≤ (Nat.factorial 8:ℝ) := by exact_mod_cast Nat.factorial_le hr'
  gcongr

#print axioms broad_center_cell
#print axioms hard_moment_transfer
end Work2.Arithmetic.CountBridge
