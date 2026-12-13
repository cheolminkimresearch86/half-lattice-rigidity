module

public import W15Moment

@[expose] public section

/-! Real normalized version of the broad eighth moment, and the sharp
power saving of the hard cutoff before discarding the decay. -/
open Set MeasureTheory
open scoped ENNReal FourierTransform
namespace Work2.Arithmetic.CountBridge

theorem narrow_off_diagonal_decay {T : ℝ} (ht : 1<T) :
    let G := 𝓕 (momentMajorant 8 (by decide) : ℝ → ℂ)
    let d := primeDiagonal T (fun _ : Fin 8 => (51/800:ℝ)) (fun _ => G)
    ‖(∫ s in Ioc (T/4) (4*T), (primeSeries T G s)^8) - d * ((4*T-T/4:ℝ):ℂ)‖ / T
      ≤ 4 * (204/25)^8 * T^(-(49/100:ℝ)) := by
  intro G d
  have hp : 0<T := by linarith
  have hs : Function.support G ⊆ Icc (-(51/800):ℝ) (51/800) := by
    apply (subset_tsupport _).trans
    simpa only [show 100*((8:ℕ):ℝ)=800 by norm_num] using momentMajorant_band 8 (by decide)
  have ho := hard_prime_off_diagonal ht (fun _ : Fin 8 => (51/800:ℝ))
    (fun _ => 32) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => G)
    (fun _ => moment_eight_fourier) (fun _ => hs)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.sum_const,nsmul_eq_mul] at ho
  refine (div_le_div_of_nonneg_right ho hp.le).trans_eq ?_
  rw [mul_div_assoc,←Real.rpow_sub_one hp.ne']
  norm_num

theorem effective_broad_eighth_normalized (rh : RiemannHypothesis) {T : ℝ}
    (hT : (3:ℝ)^8 ≤ T) :
    (∫ s in Ioc (T/4) (4*T),
      ‖physicalZeroStatistic (actual_normalizedCounting rh) (momentMajorant 8 (by decide)) s T‖^8)/T
      ≤ (broadEighthQ:ℝ) := by
  have ht : 1<T := by linarith
  have hp : 0<T := by linarith
  let Z := fun s => physicalZeroStatistic (actual_normalizedCounting rh) (momentMajorant 8 (by decide)) s T
  have hm : Measurable (fun s => ‖Z s‖^8) :=
    (physicalZeroStatistic_measurable _ _ ht).norm.pow_const 8
  have hn (s : ℝ) : 0≤‖Z s‖^8 := by positivity
  have hD : 0 ≤ (broadEighthQ:ℝ) := by exact_mod_cast broadEighthQ_nonneg
  rw [div_le_iff₀ hp,mul_comm (broadEighthQ:ℝ) T,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _)]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (effective_broad_eighth rh hT)).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le,ENNReal.toReal_ofReal hD]

#print axioms narrow_off_diagonal_decay
#print axioms effective_broad_eighth_normalized
end Work2.Arithmetic.CountBridge
