module

public import W15MomentTransfer
public import W15DiagCap
public import W15FourierMoment

@[expose] public section

/-! Independent eighth moment and weighted physical bounds. The use of
the log scale in physicalZeroStatistic and primeSeries is fixed at T. -/
open Set MeasureTheory
open scoped ENNReal FourierTransform ComplexConjugate
namespace Work2.Arithmetic.CountBridge
set_option maxHeartbeats 1000000

theorem effective_prime_eighth {T : ℝ} (hT : (3:ℝ)^8 ≤ T) :
    (∫⁻ s in Ioc (T/4) (4*T),
      (ENNReal.ofReal ‖primeSeries T (𝓕 (momentMajorant 8 (by decide):ℝ→ℂ)) s‖)^8)
      ≤ ENNReal.ofReal T * ENNReal.ofReal (hardPrimeQ:ℝ) := by
  have ht : 1<T := by linarith
  have hl : 1≤Real.log T := by linarith [hard_eighth_log hT]
  let g := momentMajorant 8 (by decide)
  have hs : tsupport (𝓕 (g:ℝ→ℂ)) ⊆ Icc (-(51/800):ℝ) (51/800) := by
    simpa only [show 100*((8:ℕ):ℝ)=800 by norm_num] using momentMajorant_band 8 (by decide)
  have hg (x : ℝ) : conj (g x)=g x := by
    unfold g
    rw [momentMajorant_apply,Complex.conj_ofReal]
  have hd := prime_diagonal_cap (by decide : 8≤(8:ℕ)) ht hl
    (fun _ => (51/800:ℝ)) (fun _ => 𝓕 (g:ℝ→ℂ))
    (by norm_num : (1:ℚ)≤32) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ x => by simpa using moment_eight_fourier x)
  have hc : 0 ≤ (diagCapQ 32:ℝ) := by exact_mod_cast diagCapQ_nonneg (by norm_num : (1:ℚ)≤32)
  unfold hardPrimeQ
  push_cast
  exact hard_prime_eighth _ hg hs moment_eight_fourier ht hc hd

theorem effective_broad_eighth (rh : RiemannHypothesis) {T : ℝ} (hT : (3:ℝ)^8 ≤ T) :
    (∫⁻ s in Ioc (T/4) (4*T),
      (ENNReal.ofReal ‖physicalZeroStatistic (actual_normalizedCounting rh) (momentMajorant 8 (by decide)) s T‖)^8)
        ≤ ENNReal.ofReal T * ENNReal.ofReal (broadEighthQ:ℝ) := by
  have hD : 0 ≤ (hardPrimeQ:ℝ) := by exact_mod_cast hardPrimeQ_nonneg
  have hw : 0 ≤ (narrowWeilQ:ℝ) := by exact_mod_cast narrowWeilQ_nonneg
  unfold broadEighthQ
  push_cast
  refine majorant_broad_eighth (by linarith : 0<T) (by positivity) hD
    (fun s => physicalZeroStatistic (actual_normalizedCounting rh) (momentMajorant 8 (by decide)) s T)
    _ ?_ (effective_prime_eighth hT)
  intro s hs
  let g := momentMajorant 8 (by decide)
  let z := physicalZeroStatistic (actual_normalizedCounting rh) g s T
  let i := ∫ x, g x
  let p := primeSeries T (𝓕 (g:ℝ→ℂ)) s
  have h1 := norm_sub_le_norm_sub_add_norm_sub z i 0
  have h2 := norm_sub_le_norm_sub_add_norm_sub (z-i) p 0
  rw [sub_zero,sub_zero] at h1 h2
  have he : ‖z-i-p‖ ≤ (narrowWeilQ:ℝ) := by
    change ‖z-i-p‖ ≤ ((4200*momentEightA:ℚ):ℝ)
    push_cast
    exact moment_eight_weil rh hT hs
  have hi : ‖i‖ ≤ 32 := moment_eight_mean
  change ‖z‖ ≤ (narrowWeilQ:ℝ)+32+‖p‖
  linarith

theorem effective_physical_moment (rh : RiemannHypothesis) {r : ℕ} (hr : 1≤r) (hr' : r≤8)
    {T : ℝ} (hT : (3:ℝ)^8 ≤ T) :
    physicalMeanWeight (actual_normalizedCounting rh) r T ≤ (momentBoundQ:ℝ)^r :=
  hard_moment_transfer rh hr hr' hT (effective_broad_eighth rh hT)

#check effective_prime_eighth
#check effective_broad_eighth
#check effective_physical_moment
#print axioms effective_prime_eighth
#print axioms effective_broad_eighth
#print axioms effective_physical_moment
end Work2.Arithmetic.CountBridge
