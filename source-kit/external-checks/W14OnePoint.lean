module

public import W14PeriodDecay
public import W12RationalThreshold
public import Work2.W8IntensityWitness

@[expose] public section
/-! Effective unrestricted one-point theorem from the exact periodic
intensity. The supplied rational seminorm bound does not depend on V. -/
open Set MeasureTheory
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W10 Work2.Model Work2.W8

def signedOneCutoff (K ε : ℚ) : ℕ :=
  max 1 (max (countPeriodCutoff (ε/(2*(4*K+1)))) (schwartzCutoffQ 1 (periodD 1 K) (ε/2)))

theorem per_one_formula (F : SchwartzMap (Coordinates 1) ℂ) {V : ℝ} (hv : 0<V) :
    perTest F V = ((Fintype.card (BaseLabel V):ℝ)/V:ℝ) • sineTest F := by
  obtain ⟨hX,hs,hm,hintensity⟩ := periodicZeta_law V hv
  let f := fun x : ℝ => F (fun _ => x)
  have hf : Integrable f := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).integrable_comp_of_integrable F.integrable
  have hI : (∫ x,f x) = ∫ x : Coordinates 1,F x := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).integral_comp' F
  have he (C : Config) : C.factorialSum F = ∑' l:C.Label, f l.1 := by
    let e : (Fin 1 ↪ C.Label) ≃ C.Label := Equiv.embeddingUnique
    unfold Config.factorialSum
    exact (e.symm.tsum_eq (fun v => F (fun i => (v i).1))).symm
  have hR : sineTest F = ∫ x : Coordinates 1,F x := by
    have hd (x : Coordinates 1) : sineDensity x = 1 :=
      (Matrix.det_fin_one (fun i j : Fin 1 => Work2.sineKernel (x i-x j))).trans (by simp)
    simp only [sineTest,hd,Complex.ofReal_one,mul_one]
  have hi := (linear_statistic_campbell hX hs (hm 1) hf).2
  rw [processIntensity,hintensity,ENNReal.toReal_mul,ENNReal.toReal_natCast,sub_zero,
    ENNReal.toReal_ofReal (by positivity),hI,mul_one_div] at hi
  rw [perTest,dite_eq_left hv,hR]
  simp_rw [he]
  exact hi

theorem one_sine_bound (F : SchwartzMap (Coordinates 1) ℂ) {K : ℚ} (hK : 0≤K)
    (hF : ∀ z, ‖F z‖ ≤ (K:ℝ)*∏ j,(1+‖z j‖)^(-(6:ℝ))) : ‖sineTest F‖ ≤ 4*(K:ℝ) := by
  let f := fun x : ℝ => F (fun _ => x)
  have hf : Integrable f := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).integrable_comp_of_integrable F.integrable
  have hI : (∫ x,f x) = ∫ x : Coordinates 1,F x := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).integral_comp' F
  have hR : sineTest F = ∫ x : Coordinates 1,F x := by
    have hd (x : Coordinates 1) : sineDensity x = 1 :=
      (Matrix.det_fin_one (fun i j : Fin 1 => Work2.sineKernel (x i-x j))).trans (by simp)
    simp only [sineTest,hd,Complex.ofReal_one,mul_one]
  rw [hR,←hI,mul_comm]
  have hk : 0≤(K:ℝ) := by exact_mod_cast hK
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left endWeight_mass hk)
  rw [←integral_const_mul]
  apply integral_mono hf.norm (endWeight_integrable.const_mul (K:ℝ))
  intro x
  change ‖f x‖ ≤ (K:ℝ)*endWeight x
  apply (hF (fun _ => x)).trans
  rw [Fin.prod_univ_one,Real.norm_eq_abs,Real.rpow_neg (by positivity),
    Real.rpow_ofNat,endWeight,←one_div]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by linarith [abs_nonneg x]) (by norm_num : 2 ≤ (6:ℕ)))) hk

theorem signed_one_cutoff_spec (rh : RiemannHypothesis) (F : SchwartzMap (Coordinates 1) ℂ)
    {K ε : ℚ} (hK : 0≤K) (he : 0<ε)
    (hF : ∀ z, ‖F z‖ ≤ (K:ℝ)*∏ j,(1+‖z j‖)^(-(6:ℝ))) {V : ℝ}
    (hV : (signedOneCutoff K ε:ℝ)≤V) :
    ‖signedTest (actual_normalizedCounting rh) F V - sineTest F‖ ≤ (ε:ℝ) := by
  unfold signedOneCutoff at hV
  simp only [Nat.cast_max,Nat.cast_one,max_le_iff] at hV
  have hv : 0<V := by linarith [hV.1]
  have hp := (actual_period_decay rh F hK hF V hV.1).trans
    (schwartz_cutoff_spec 1 _ (ε/2) (periodD_nonneg _ hK) (by positivity) hV.2.2)
  have hc := period_cutoff_accuracy rh (ε/(2*(4*K+1))) (by positivity) hV.2.1
  have hk : 0≤(K:ℝ) := by exact_mod_cast hK
  have hh : 0<(ε:ℝ) := by exact_mod_cast he
  have hper : ‖perTest F V - sineTest F‖ ≤ (ε:ℝ)/2 := by
    have hsub (r : ℝ) : r • sineTest F - sineTest F = (r-1) • sineTest F := by rw [sub_smul,one_smul]
    rw [per_one_formula F hv,hsub,norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul hc (one_sine_bound F hK hF) (norm_nonneg _) (by positivity)).trans
    push_cast
    field_simp
    linarith
  rw [norm_sub_rev] at hp
  apply (norm_sub_le_norm_sub_add_norm_sub _ (perTest F V) _).trans
  push_cast at hp
  linarith

#check signed_one_cutoff_spec
#print axioms signed_one_cutoff_spec
end Work2.Arithmetic.CountBridge
