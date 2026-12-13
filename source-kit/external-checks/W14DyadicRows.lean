module

public import W14Unfolding
public import W14FinalThreshold
public import W14Arithmetic

@[expose] public section

/-! The remaining quantitative obligation can be confined to dyadic averages.
The program below requires only finite natural cutoff data, not a rate for each V.
A nonconstructive existence proof of such data is deliberately separate. -/
open Filter MeasureTheory
open scoped Topology
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W8 Work2.Model Work2.Quantitative

def dyadicSmallCutoff (ε : ℚ) (N : CertificateTag → ℕ) (i : CertificateTag) : ℕ :=
  cumulativeSignedFloor i.order (rationalProbeK (ε/400) i) (accuracyQ (ε/400)/2) (N i)

def dyadicLargeCutoff (L : ℕ) : ℕ := cumulativeSignedFloor 2 largePaperK (1/2) L

def dyadicPeriodFloor (ε : ℚ) (N : CertificateTag → ℕ) (L : ℕ) : ℕ :=
  rationalPeriodFloor ε (dyadicSmallCutoff ε N) (dyadicLargeCutoff L)

def DyadicRows (rh : RiemannHypothesis) (ε : ℚ) (he : 0<ε)
    (N : CertificateTag → ℕ) (L : ℕ) : Prop :=
  if hu : ε≤25 then
    ∀ i : CertificateTag, 2 ≤ i.order → ∀ T : ℝ, (N i:ℝ)≤T →
      let F := (rationalProbe (smallQ_pos he) (smallQ_le hu) i).test
      ‖dyadicAverage (signedTuple (actual_normalizedCounting rh) F) T - sineTest F‖ ≤
        (accuracyQ (ε/400):ℝ)/4
  else ∀ T : ℝ,(L:ℝ)≤T →
    ‖dyadicAverage (signedTuple (actual_normalizedCounting rh) largePaperTest) T -
      sineTest largePaperTest‖ ≤ 1/4

theorem rational_corollary_from_dyadic (rh : RiemannHypothesis) (d : ℝ)
    (hd : 0<d) (hd' : d<1/2) (ε : ℚ) (he : 0<ε)
    (N : CertificateTag → ℕ) (L : ℕ) (h : DyadicRows rh ε he N L)
    {V : ℝ} (hV : (dyadicPeriodFloor ε N L:ℝ)≤V) :
    let h := actual_normalizedCounting rh
    let M := corollaryM ε
    let δ := radius M d
    (ε:ℝ)≤fullShortDensity h d V →
      M⁻¹^2≤fullDefectDensity h M δ V ∧ M⁻¹^2≤fullDefectDensity h (2*M) (δ/2) V := by
  refine rational_corollary_from_signed_rates rh d hd hd' ε he _ _ ?_ hV
  unfold DyadicRows at h
  by_cases hu : ε≤25
  · rw [dite_eq_left hu] at h ⊢
    intro i hi V hv
    obtain ⟨hk,hf⟩ := rationalProbe_decay (smallQ_pos he) (smallQ_le hu) i
    have ep : 0<accuracyQ (ε/400) := by unfold accuracyQ; positivity
    have hh := cumulative_signed_floor_spec rh _ hk (half_pos ep)
      (fun x => (hf x).trans (mul_le_mul_of_nonneg_left (sixth_fourth x) (by exact_mod_cast hk)))
      (N i) (fun T ht => (h i hi T ht).trans_eq (by push_cast;ring)) hv
    simpa using hh
  · rw [dite_eq_right hu] at h ⊢
    intro V hv
    have hh := cumulative_signed_floor_spec rh largePaperTest largePaperK_nonneg
      (show (0:ℚ)<1/2 by norm_num)
      (fun x => (largePaperTest_decay x).trans (mul_le_mul_of_nonneg_left (sixth_fourth x)
        (by exact_mod_cast largePaperK_nonneg)))
      L (fun T ht => (h T ht).trans_eq (by norm_num)) hv
    simpa using hh

/-- A qualitative limit used only to distinguish availability of some natural
bounds from the effective problem of computing bounds as a function of ε. -/
theorem dyadic_strict_limit (rh : RiemannHypothesis) {n : ℕ} (hn : 2≤n)
    (F : SchwartzMap (Coordinates n) ℂ) (hf : StrictTest F) :
    Tendsto (dyadicAverage (signedTuple (actual_normalizedCounting rh) F)) atTop (𝓝 (sineTest F)) := by
  let h := actual_normalizedCounting rh
  have hm := actual_uniformPhysicalMoment rh (n:=n) (by omega)
  have hp : Tendsto (physicalTest h F) atTop (𝓝 (sineTest F)) :=
    physical_tensor_extension h hm (fun G hg =>
      physical_tensor_limit _ (Weil.Native.actualTranslatedExplicitFormula rh)
        (fun _ hn => actual_uniformPhysicalMoment rh hn) (by omega) G hg) F hf
  obtain ⟨D,hD,hd⟩ := physical_dyadic_error h (actual_signedCellGrowth rh) F
  obtain ⟨B,hB,hb⟩ := hm
  have rate : Tendsto (fun T : ℝ => D*B/Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have herr : Tendsto (fun T => dyadicAverage (signedTuple h F) T - physicalTest h F T) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ rate
    filter_upwards [hb,eventually_ge_atTop (4*Real.pi),Real.tendsto_log_atTop.eventually_ge_atTop 7] with T ht hv hl
    exact (hd T hv hl).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hD) (by linarith))
  simpa only [sub_add_cancel,zero_add] using herr.add hp

#print axioms rational_corollary_from_dyadic
#print axioms dyadic_strict_limit
end Work2.Arithmetic.CountBridge
