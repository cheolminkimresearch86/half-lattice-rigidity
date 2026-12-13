module
public import Work2.W9PhysicalSum
import all Work2.W9PhysicalSum
@[expose] public section

/-! A finite-height version of the existing summation bound and a reduction
to a single nonnegative factorial probe on a unit cell. -/
open Finset MeasureTheory Set Filter
open scoped ENNReal
namespace Work2.Arithmetic
open W10

theorem finite_physical_weight (h : normalizedCounting) {n : ℕ} (hn : 0<n) {K : ℝ} (hK : 0≤K)
    {T : ℝ} (hT : 1<T) (hlog : 2*Real.pi≤Real.log T)
    (hcell : ∀ j : ℤ,
      (∫⁻ s in Ioc T (2*T),((scaledPhysicalCell h (Real.log T/(2*Real.pi)) s j).card:ℝ≥0∞)^n) ≤
      ENNReal.ofReal T*(ENNReal.ofReal (K*(1+|(j:ℝ)|)))^n) :
    physicalMeanWeight h n T ≤ (K*96)^n := by
  have hTp : 0<T := by linarith
  let a := Real.log T/(2*Real.pi)
  have ha : 1≤a := (le_div_iff₀ (by positivity)).2 (by linarith)
  let N := fun j s => ((scaledPhysicalCell h a s j).card:ℝ≥0∞)
  let B := fun j : ℤ => ENNReal.ofReal (K*(1+|(j:ℝ)|))
  have H := weighted_moment_sum hn N (scaled_count_measurable h ha) (fun j => ENNReal.ofReal (W j)) B (ENNReal.ofReal T) hcell
  have he (j : ℤ) : ENNReal.ofReal (W j)*B j=ENNReal.ofReal (K*tailWeight j) := by
    rw [show B j = ENNReal.ofReal (K*(1+|(j:ℝ)|)) from rfl,←ENNReal.ofReal_mul (W_nonneg _)]
    congr 1;dsimp [W];field_simp
  simp_rw [he] at H
  have h0 (j : ℤ) : 0≤K*tailWeight j := by unfold tailWeight;positivity
  rw [←ENNReal.ofReal_tsum_of_nonneg h0 (tailWeight_summable.mul_left K),tsum_mul_left] at H
  have hh := (lintegral_mono (μ:=volume.restrict (Ioc T (2*T))) (fun s => physical_weight_le_cells h n (s:=s) ha)).trans H
  have hp (s : ℝ) : 0≤physicalWeight h n T s := pow_nonneg (tsum_nonneg fun _ => polyWeight_nonneg _) n
  have hi := (physical_integrable (n:=n) h (0:SchwartzMap (Model.Coordinates n) ℂ) hT).2
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp),
    ←ENNReal.ofReal_pow (mul_nonneg hK (tsum_nonneg fun j => by unfold tailWeight;positivity)),←ENNReal.ofReal_mul hTp.le] at hh
  have hZ : 0≤∑' j,tailWeight j := tsum_nonneg (fun j => by unfold tailWeight;positivity)
  have hR := (ENNReal.ofReal_le_ofReal_iff (show 0≤T*(K*(∑' j,tailWeight j))^n by positivity)).mp hh
  apply (div_le_iff₀ hTp).mpr
  calc _ ≤ T*(K*(∑' j,tailWeight j))^n := hR
       _ ≤ (K*96)^n*T := by rw [mul_comm T];gcongr;exact tailWeight_mass

def zeroCellCap (n U : ℕ) := 1 + (2*n)^n + 4^n*U

theorem zero_cell_integral {n : ℕ} (hn : 1≤n) (h : normalizedCounting)
    (F : SchwartzMap (Model.Coordinates n) ℂ) {T : ℝ} (ht : 1<T)
    (hpt : ∀ s, ((scaledPhysicalCell h (Real.log T/(2*Real.pi)) s 0).card:ℝ)^n ≤
      (2*n:ℝ)^n + 4^n*(physicalTuple h F T s).re)
    {U : ℕ} (hu : ‖physicalTest h F T‖ ≤ (U:ℝ)) :
    (∫⁻ s in Ioc T (2*T), ((scaledPhysicalCell h (Real.log T/(2*Real.pi)) s 0).card:ℝ≥0∞)^n)
      ≤ ENNReal.ofReal T * (ENNReal.ofReal (zeroCellCap n U:ℝ))^n := by
  let : IsFiniteMeasure (volume.restrict (Ioc T (2*T))) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have ht0 : 0<T := by linarith
  let Y := fun s => (2*n:ℝ)^n + 4^n*(physicalTuple h F T s).re
  have hi := (physical_integrable h F ht).1
  have hY : IntegrableOn Y (Ioc T (2*T)) :=
    (integrable_const _).add (hi.re.const_mul _)
  have h0 (s : ℝ) : 0 ≤ Y s := le_trans (by positivity) (hpt s)
  have hsum : (∫ s in Ioc T (2*T), Y s) ≤ T * ((2*n:ℝ)^n + 4^n*(U:ℝ)) := by
    have he : (∫ s in Ioc T (2*T), (physicalTuple h F T s).re) ≤ (U:ℝ)*T := by
      rw [← RCLike.re_eq_complex_re,integral_re hi,RCLike.re_eq_complex_re]
      apply (Complex.re_le_norm _).trans
      unfold physicalTest at hu
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0] at hu
      exact (div_le_iff₀ ht0).mp hu
    dsimp [Y]
    have hri : IntegrableOn (fun s => (physicalTuple h F T s).re) (Ioc T (2*T)) := hi.re
    rw [integral_add (integrable_const _) (hri.const_mul _),integral_const,integral_const_mul,
      Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith),smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left he (show (0:ℝ)≤4^n by positivity)]
  have h1 : 1 ≤ (zeroCellCap n U:ℝ) := by unfold zeroCellCap;push_cast; linarith [show (0:ℝ)≤ (2*n:ℝ)^n by positivity,show (0:ℝ)≤4^n*(U:ℝ) by positivity]
  have hcap : (2*n:ℝ)^n + 4^n*(U:ℝ) ≤ (zeroCellCap n U:ℝ)^n := by
    apply le_trans _ (le_self_pow₀ h1 (by omega : n ≠ 0))
    unfold zeroCellCap
    push_cast
    linarith
  refine le_trans (b := (∫⁻ s in Ioc T (2*T), ENNReal.ofReal (Y s))) ?_ ?_
  · apply lintegral_mono
    intro s
    have hx := ENNReal.ofReal_le_ofReal (hpt s)
    rwa [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast] at hx
  rw [←ofReal_integral_eq_lintegral_ofReal hY (ae_of_all _ h0),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul ht0.le]
  exact ENNReal.ofReal_le_ofReal (hsum.trans (mul_le_mul_of_nonneg_left hcap ht0.le))

#print axioms zero_cell_integral
#print axioms finite_physical_weight
end Work2.Arithmetic
