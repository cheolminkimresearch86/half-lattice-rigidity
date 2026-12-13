module

public import Work2.MimicCovariance
public import Work2.SuspendedPairStatistic
public import Work2.PairSpectralMeasure

@[expose] public section

/-! Full order-two Fourier-restricted matching for the actual suspended C/B/P/J
mixture. At the endpoints of the relative frequency interval the alternating
component vanishes for every strictly supported physical test. -/
noncomputable section
open MeasureTheory SchwartzMap Set Filter
namespace Work2

theorem alternating_half_samples (f : SchwartzMap ℝ ℂ)
    (hf : tsupport (fourierTransformCLM ℝ f) ⊆ Ioo (-1) 1) :
    (∑' k : ℤ, f ((k:ℝ)/2)*(-1:ℂ)^k) = 0 := by
  have h := poisson_half_modulated f hf 1 (by norm_num)
  have he (k : ℤ) : fourier k ((1/2:ℝ) : UnitAddCircle) = (-1:ℂ)^k := by
    rw [fourier_coe_apply, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  have hzero : (-1:ℝ) ∉ tsupport (fourierTransformCLM ℝ f) := by
    intro h
    exact (lt_irrefl _) (hf h).1
  simpa only [he,image_eq_zero_of_notMem_tsupport hzero,mul_zero] using h

namespace Model
theorem integral_reference_marginal (F : SchwartzMap (Coordinates 2) ℂ) :
    (∫ x : Coordinates 2, F x * (sineDensity x:ℂ)) =
      ∫ u, marginalTest F u * (1-(sineKernel u:ℂ)^2) := by
  let G := fun z : ℝ × ℝ => F (pairChart z) * (1-(sineKernel z.2:ℂ)^2)
  have hc : Continuous pairChart := by
    apply continuous_pi; intro i; fin_cases i
    · exact continuous_fst
    · exact continuous_fst.add continuous_snd
  have hi : Integrable G := by
    have hF : Integrable (fun z : ℝ × ℝ => F (pairChart z)) :=
      (pairChart_preserving.integrable_comp_emb pairChart.measurableEmbedding).mpr F.integrable
    apply hF.norm.mono'
    · exact ((F.continuous.comp hc).mul (continuous_const.sub
        ((Complex.continuous_ofReal.comp (continuous_sineKernel.comp continuous_snd)).pow 2))).aestronglyMeasurable
    · apply ae_of_all
      intro z
      dsimp only [G]
      rw [norm_mul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      have hs : (sineKernel z.2)^2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one _)
      rw [show (1-(sineKernel z.2:ℂ)^2) = ((1-(sineKernel z.2)^2:ℝ):ℂ) by push_cast; rfl,
        Complex.norm_real,Real.norm_of_nonneg (by linarith)]
      nlinarith [sq_nonneg (sineKernel z.2)]
  rw [← pairChart_preserving.integral_comp pairChart.measurableEmbedding]
  calc
    _ = ∫ z : ℝ × ℝ, G z := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      dsimp only [G]
      have hd : sineDensity (pairChart z) = 1 - sineKernel z.2 ^ 2 := by
        refine (Matrix.det_fin_two (fun i j : Fin 2 => sineKernel (pairChart z i - pairChart z j))).trans ?_
        simp only [sub_self,sineKernel_zero,mul_one,
        pairChart_zero,pairChart_one,show z.1-(z.1+z.2) = -z.2 by ring,
        add_sub_cancel_left,sineKernel_neg,sq]
      rw [hd, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    _ = _ := by
      change (∫ z : ℝ × ℝ, G z ∂volume.prod volume) = _
      rw [integral_prod_symm _ hi]
      apply integral_congr_ae
      apply ae_of_all
      intro u
      dsimp only [G]
      rw [integral_mul_const,marginalTest_apply]
end Model

namespace Suspension
open Model
local notation "Q" => (Sharpness.latticeLaw)
local notation "P" => (suspendedSource Q)

theorem sharpness_factorial_pair_coefficient (j : ℤ) :
    2*(∫ N, (distinctPairCount N 0 j : ℝ) ∂Q) =
      (1-(halfSine j)^2)/2 + (1/16)*(-1:ℝ)^j := by
  by_cases hj : j=0
  · subst j
    simpa [distinctPairCount,falling2] using Sharpness.ordered_collision_intensity
  have hL (i : ℤ) : MemLp (fun N : ℤ → ℕ => (N i:ℝ)) 2 Q := by
    apply MemLp.of_bound (((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (measurable_pi_apply i)).aestronglyMeasurable) 2
    filter_upwards [Sharpness.lattice_sites_bounded] with N hN
    simpa using (show (N i : ℝ) ≤ 2 by exact_mod_cast hN i)
  have hm (i : ℤ) : (∫ N : ℤ → ℕ, (N i:ℝ) ∂Q) = 1/2 := by
    have he := occupation_expectation measurable_config sharpness_unit_intensity
      (ae_of_all P (fun a => lattice_supported a.1 a.2)) i
    rwa [occupationLaw_suspended] at he
  have hC := occupationCov_of_formula Q (fun i => by simpa [add_comm] using Sharpness.latticeLaw_shift i)
    (1/16) Sharpness.mimic_pair_formula j
  have hu := uncentered_pair Q hL hm j
  simp [distinctPairCount,hj]
  rw [referenceCov,if_neg hj] at hC
  linarith

theorem sharpness_matches_two : Matches P (fun a => config a.1 a.2) 2 := by
  intro F hF
  let f := marginalTest F
  have hf := strict_marginalTest F hF
  rw [suspended_pair_statistic,integral_reference_marginal]
  let A := fun j : ℤ => f ((j:ℝ)/2) * (1-(halfSine j:ℂ)^2)
  let B := fun j : ℤ => f ((j:ℝ)/2) * (-1:ℂ)^j
  have hA : Summable A := by
    apply Summable.of_norm_bounded (Work2.summable_half_samples f).norm
    intro j
    dsimp only [A]; rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    have h := Config.halfSine_sq_le_one j
    rw [show (1-(halfSine j:ℂ)^2) = ((1-(halfSine j)^2:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    nlinarith [sq_nonneg (halfSine j)]
  have hB : Summable B := by
    apply Summable.of_norm_bounded (Work2.summable_half_samples f).norm
    intro j
    simp [B,norm_mul,norm_zpow]
  have he (j : ℤ) :
      (2 * ((∫ N, (distinctPairCount N 0 j : ℝ) ∂Q : ℝ):ℂ)) * marginalTest F ((j:ℝ)/2) =
      (1/2:ℂ)*A j + (1/16:ℂ)*B j := by
    have hh := congrArg Complex.ofReal (sharpness_factorial_pair_coefficient j)
    push_cast at hh
    rw [hh]
    dsimp [A,B,f]; ring
  simp_rw [he]
  rw [(hA.mul_left _).tsum_add (hB.mul_left _),tsum_mul_left,tsum_mul_left,
    show (∑' j, A j) = 2*∫ x, f x*(1-(sineKernel x:ℂ)^2) from half_grid_pair_reference f hf,
    show (∑' j, B j) = 0 from alternating_half_samples f hf]
  ring

#print axioms sharpness_factorial_pair_coefficient
#print axioms sharpness_matches_two
end Suspension
end Work2
