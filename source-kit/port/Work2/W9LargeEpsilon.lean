module

public import Work2.W9PhaseChange
public import Work2.W9SharpLimit
public import Work2.W8SmallMass

@[expose] public section

/-! Actual strict arithmetic test for the epsilon>25 branch of Corollary 1. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology FourierTransform
namespace Work2.Arithmetic
open Model W8 Cutoffs

def smallPairAnchor := narrowAnchor (1/4) (by norm_num)
def largeEpsTest := anchoredPair smallPairAnchor smallPairTest

theorem largeEps_strict : StrictTest largeEpsTest :=
  strict_anchoredPair _ _ (narrowAnchor_support (1/4) (by norm_num)) smallPairTest_band (by norm_num)

theorem radius_mass_le_six {V d : ℝ} (hV : 0<V) (hd : d≤1/2)
    (ht : ‖perTest largeEpsTest V - sineTest largeEpsTest‖ ≤ 1) :
    periodicIntensity V (Icc (-d) d) ≤ 6 := by
  let X := periodicZeta V hV
  let μ := factorialPairReduced Suspension.phaseLaw X
  obtain ⟨hX,hs,hm,_⟩ := periodicZeta_law V hV
  haveI : IsFiniteMeasureOnCompacts μ := finiteOnCompacts_factorialPairReduced hX (hm 2)
  have hi := integrable_schwartz_factorial hX hs (hm 2) smallPairTest
  have ha := factorial_pair_anchor hX hs (hm 2) smallPairAnchor.integrable hi
  have he : (largeEpsTest : Coordinates 2→ℂ) = fun x => smallPairAnchor (x 0)*smallPairTest (x 1-x 0) :=
    funext (anchoredPair_apply _ _)
  have hw : (∫ x,smallPairAnchor x)=1 := narrowAnchor_integral (1/4) (by norm_num)
  have hR := reference_anchoredPair smallPairAnchor smallPairTest
  rw [hw,one_mul] at ha hR
  unfold perTest sineTest at ht
  change (∫ z : Coordinates 2,largeEpsTest z*(sineDensity z:ℂ)) = _ at hR
  rw [dif_pos hV,hR,he,ha] at ht
  have hval : (∫ x,(smallPairTest x).re ∂μ) ≤ 3 := by
    have hp := (Complex.abs_re_le_norm _).trans ht
    have href := pairReference_re smallPairTest
    rw [← RCLike.re_eq_complex_re,integral_re hi]
    push_cast at hp
    rw [Complex.sub_re,←href] at hp
    rw [RCLike.re_eq_complex_re]
    linarith [(abs_le.mp hp).2,smallPair_reference_upper]
  let B := Icc (-d) d
  have hB : Integrable (B.indicator (fun _ => (1/2:ℝ))) μ :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hle (x : ℝ) : B.indicator (fun _ => (1/2:ℝ)) x ≤ (smallPairTest x).re := by
    rw [smallPairTest_apply,Complex.ofReal_re]
    by_cases hx : x∈B
    · rw [indicator_of_mem hx];exact smallPairWeight_lower ((abs_le.mpr hx).trans hd)
    · rw [indicator_of_notMem hx];exact smallPairWeight_nonneg _
  have hh := integral_mono hB hi.re hle
  rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,RCLike.re_eq_complex_re] at hh
  rw [periodicIntensity,dif_pos hV]
  change μ.real B≤6
  linarith

theorem short_mass_le_seven (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (d : ℝ) (hd : 0≤d) (hd' : d≤1/2)
    (ht : Tendsto (perTest largeEpsTest) atTop (𝓝 (sineTest largeEpsTest))) :
    ∀ᶠ V : ℝ in atTop, (ordinates h).shortDensity d V ≤ 7 := by
  have h1 := (Metric.tendsto_nhds.mp ht) 1 one_pos
  have h2 := (short_transfer h hg d hd).eventually_const_lt (show (-1:ℝ)<0 by norm_num)
  filter_upwards [h1,h2,eventually_gt_atTop (0:ℝ)] with V hV ht hp
  have h6 := radius_mass_le_six hp hd' (by simpa [dist_eq_norm] using hV.le)
  linarith

#print axioms largeEps_strict
#print axioms short_mass_le_seven
end Work2.Arithmetic
