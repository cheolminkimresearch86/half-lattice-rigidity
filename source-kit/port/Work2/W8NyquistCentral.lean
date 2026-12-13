module

public import Work2.W8SpecifiedBump
public import Work2.W8Nyquist

@[expose] public section

/-! The central smooth cutoff in the finite seven-statistic condition and
the frequency comparison with the two narrow translated edge weights. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal FourierTransform ContDiff
namespace Work2.W8
open Cutoffs

def centralWeight (γ : ℝ) (hγ : 0<γ) : ℝ → ℝ :=
  window (paperKernel (γ/4) (by positivity)) (1-5*γ/4)

theorem central_admissible {γ : ℝ} (hγ : 0<γ) : AdmissibleWeight (centralWeight γ hγ) := by
  let K := paperKernel (γ/4) (by positivity : 0<γ/4)
  have hk := paperKernel_smooth (by positivity : 0<γ/4)
  exact ⟨(window_smooth K hk _).continuous,window_compact K _,
    (physical_eq_inverseWeight K hk _) ▸ schwartz_cellEnvelope (physicalTest K hk _)⟩

private theorem absolute_interval {r : ℝ} (hr : 0≤r) : (∫ x in Icc (-r) r, |x|) = r^2 := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -r≤r)]
  have hp : (∫ x in (0:ℝ)..r, |x|) = r^2/2 := by
    rw [intervalIntegral.integral_congr (g:=fun x:ℝ => x)]
    · norm_num [integral_id]
    · intro x hx
      rw [uIcc_of_le hr] at hx
      exact abs_of_nonneg hx.1
  have hn : (∫ x in -r..0, |x|) = r^2/2 := by
    have hn := intervalIntegral.integral_comp_neg (fun x:ℝ => |x|) (a:=0) (b:=r)
    simp only [abs_neg,neg_zero] at hn
    exact hn.symm.trans hp
  rw [←intervalIntegral.integral_add_adjacent_intervals (b:=0) (continuous_abs.intervalIntegrable _ _) (continuous_abs.intervalIntegrable _ _),hp,hn]
  ring

theorem central_sine_floor {γ : ℝ} (hγ : 0<γ) (h : γ≤1/16) :
    2-3*γ ≤ sinePairing (centralWeight γ hγ) := by
  let r := 1-3*γ/2
  have hr : 0≤r := by dsimp [r];linarith
  have h1 : r≤1 := by dsimp [r];linarith
  let b := centralWeight γ hγ
  have hi : Integrable b := window_integrable _ _
  have hb (u : ℝ) (hu : u∈Icc (-r) r) : b u=1 := by
    apply window_plateau
    dsimp [r] at hu
    linarith [abs_le.mpr hu]
  have h0 := hb 0 ⟨by linarith,hr⟩
  let F (x : ℝ) := b x*min |x| 1
  have hF : Integrable F := by
    apply hi.norm.mono' (hi.aestronglyMeasurable.mul (continuous_abs.min continuous_const).aestronglyMeasurable)
    exact ae_of_all _ fun x => by change |b x*min |x| 1|≤|b x|;rw [abs_mul,abs_of_nonneg (le_min (abs_nonneg x) zero_le_one : 0 ≤ min |x| 1)]
                                  exact mul_le_of_le_one_right (abs_nonneg _) (min_le_right _ _)
  have hle : r^2 ≤ ∫ x, F x := by
    rw [←absolute_interval hr]
    calc
      _ = ∫ x in Icc (-r) r, F x := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        simp only [F,hb x hx,one_mul,min_eq_left ((abs_le.mpr hx).trans h1)]
      _ ≤ _ := setIntegral_le_integral hF (ae_of_all _ fun x => mul_nonneg (window_nonneg _ _ _) (le_min (abs_nonneg _) zero_le_one))
  rw [sinePairing_admissible (central_admissible hγ)]
  change 2-3*γ≤b 0+∫ x,F x
  rw [h0]
  dsimp [r] at hle
  nlinarith [sq_nonneg γ]

theorem central_edge_domination {γ : ℝ} (hγ : 0<γ) (hh : γ≤1/16) {B : ℝ→ℝ}
    (hB : ∀ x, B x≤1) (hS : ∀ x, B x≠0 → |x-1|≤γ/20) :
    ∀ x, centralWeight γ hγ x+(9/20)*(B x+B (-x))≤nyquistWeight γ hγ x := by
  intro x
  have hcent : centralWeight γ hγ x≠0 → |x|≤1-γ := by
    intro h
    have ht := window_support (paperKernel (γ/4) (by positivity : 0<γ/4)) (1-5*γ/4) (subset_tsupport _ h)
    exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  by_cases hc : centralWeight γ hγ x=0
  · rw [hc,zero_add]
    by_cases h : B x=0
    · rw [h,zero_add]
      by_cases h' : B (-x)=0
      · rw [h',mul_zero];exact window_nonneg _ _ _
      · have hp := nyquistWeight_edge_floor hγ hh (hS _ h')
        have he : nyquistWeight γ hγ (-x)=nyquistWeight γ hγ x := window_even _ _ _
        rw [he] at hp;linarith [hB (-x)]
    · have he := abs_le.mp (hS _ h)
      have h' : B (-x)=0 := by
        by_contra hn
        have := abs_le.mp (hS _ hn);linarith [this.1,he.1]
      rw [h',add_zero];linarith [nyquistWeight_edge_floor hγ hh (hS _ h),hB x]
  · have hp := hcent hc
    have hpos := abs_le.mp hp
    have hbx : B x=0 := by by_contra hn;have := abs_le.mp (hS x hn);linarith [this.1,hpos.2]
    have hbn : B (-x)=0 := by by_contra hn;have := abs_le.mp (hS _ hn);linarith [this.1,hpos.1]
    have he : nyquistWeight γ hγ x=1 := window_plateau _ _ _ hp
    simp only [hbx,hbn,add_zero,mul_zero,he];exact window_le_one _ _ _

#print axioms central_sine_floor
#print axioms central_edge_domination
end Work2.W8
