module

public import W15Product
public import W15PrimeConstants

@[expose] public section

/-! Bound the unsmoothed mean itself. This allows us to absorb the cost
of centering without first estimating the limiting diagrams. -/
open Finset Filter MeasureTheory Set
open scoped FourierTransform Topology ContDiff
namespace Work2.Arithmetic
namespace Rate

def loss (K : ℚ) : ℚ := 1+K+1200*K
def transfer (K M : ℚ) : ℚ := 4 * loss K * (loss K)^4 * (1+M^4)
def logCost (K M : ℚ) : ℚ := transfer K M + primeOrdinaryQ (2*K) (16*K)
def rough (K M : ℚ) : ℚ := (K*M)^4
def square (K M : ℚ) : ℚ := (K*M)^8

theorem large_height {T : ℝ} (ht : (3:ℝ)^8 ≤ T) : 1<T ∧ 1≤Real.log T := by
  have hh : 3 ≤ T := by linarith
  exact ⟨by linarith,(Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hh)⟩

theorem logCost_nonneg {K M : ℚ} (hk : 1≤K) (hm : 1≤M) : 0≤logCost K M := by
  apply add_nonneg _ (primeOrdinaryQ_nonneg (by linarith) (by linarith))
  unfold transfer loss
  positivity

variable {A : Type*} [Fintype A]

theorem physical_average_bound (h : normalizedCounting) (g : A → SchwartzMap ℝ ℂ)
    {K M T : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hn : Fintype.card A ≤ 4)
    (hg : ∀ i x, ‖g i x‖ ≤ K/(1+|x|)^4) (ht : 1<T)
    (hc : physicalMeanWeight h (Fintype.card A) T ≤ M^(Fintype.card A)) :
    ‖(T:ℂ)⁻¹ * (∫ x in Ioc T (2*T), ∏ i, physicalZeroStatistic h (g i) x T)‖ ≤ (K*M)^4 := by
  have hp := zero_lt_one.trans ht
  let n := Fintype.card A
  have hi := (physical_integrable h (0:SchwartzMap (Model.Coordinates n) ℂ) ht).2
  have hb := norm_integral_le_of_norm_le (f:=fun x => ∏ i,physicalZeroStatistic h (g i) x T)
    (hi.const_mul (K^n)) (ae_of_all _ (explicit_product_mass h g (zero_le_one.trans hK) hg ht))
  rw [integral_const_mul] at hb
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,inv_mul_le_iff₀ hp]
  refine hb.trans ?_
  calc
    _ ≤ K^n * (M^n*T) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp hc) (by positivity)
    _ = T*(K*M)^n := by rw [mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hK hM) hn) hp.le

theorem physical_transfer (h : normalizedCounting) (g : A → SchwartzMap ℝ ℂ)
    (b : A → ℝ) (hs : ∀ i,tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Icc (-b i) (b i))
    {K M : ℚ} {T : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hn : Fintype.card A ≤ 4)
    (hg : ∀ i x, ‖g i x‖ ≤ (K:ℝ)/(1+|x|)^4) (ht : 1<T) (hl : 1≤Real.log T)
    (hmean : physicalMeanWeight h (Fintype.card A) T ≤ (M:ℝ)^(Fintype.card A))
    (herr : ∀ s ∈ Ioc T (2*T), ∀ i, ‖physicalZeroStatistic h (g i) s T - (∫ x,g i x) -
        primeSeries T (𝓕 (g i : ℝ → ℂ)) s‖ ≤ 1200*(K:ℝ) / Real.log T)
    {w : ℝ → ℂ} (hw : Continuous w) (hc : HasCompactSupport w)
    (hsupp : tsupport w ⊆ Icc 1 2) (hw1 : ∀ x, ‖w x‖ ≤ 1) :
    ‖(T:ℂ)⁻¹ * (∫ x : ℝ,w (x/T) * ∏ i,physicalZeroStatistic h (g i) x T) -
      (T:ℂ)⁻¹ * (∫ x : ℝ,w (x/T) * ∏ i,physicalPrimeApprox (g i) T x)‖ ≤
      (transfer K M:ℝ)/Real.log T := by
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hf : Measurable (fun x => ∏ i,physicalZeroStatistic h (g i) x T) :=
    Finset.measurable_prod _ (fun i _ => physicalZeroStatistic_measurable h (g i) ht)
  have hp : Continuous (fun x => ∏ i,physicalPrimeApprox (g i) T x) :=
    continuous_finsetProd _ (fun i _ => continuous_const.add
      (primeSeries_continuous_of_band ht _ ((subset_tsupport _).trans (hs i))))
  let D := 1+(K:ℝ)+1200*K
  let n := Fintype.card A
  have hd : 1 ≤ D := by dsimp [D];linarith
  refine (smooth_height_error h n ht hw hc hsupp hf hp hw1
    (by positivity : 0≤(n:ℝ)*D*D^n/1)
    (fun x hx => by
      rw [div_one]
      exact explicit_product_error h g (by positivity) (by positivity) hg ht hl (herr x hx))).trans ?_
  rw [div_one,one_mul,←mul_div_right_comm]
  unfold transfer loss
  push_cast
  apply div_le_div_of_nonneg_right _ (by linarith)
  have hn' : (n:ℝ) ≤ 4 := by exact_mod_cast hn
  have hD := pow_le_pow_right₀ hd hn
  have hM' := hmean.trans (pow_le_pow_right₀ hm hn)
  change (n:ℝ)*D*D^n*(1+_) ≤ 4*D*D^4*(1+(M:ℝ)^4)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right hM' 1) (by positivity))
  gcongr

theorem absorb {x z y : ℂ} {α η B R τ : ℝ}
    (he : 0≤η) (hu : η≤1/4) (ht : 0<τ) (hx : ‖x‖≤R)
    (hcut : ‖x-z-y‖ ≤ α*B+(α⁻¹+‖z‖)*η)
    (hy : ‖y‖≤τ/8+τ/8)
    (ha : α*B≤τ/8) (hη : (α⁻¹+R)*η≤τ/8) :
    ‖x-z‖≤τ := by
  have h : ‖z‖ ≤ R+‖x-z‖ := by
    have a := _root_.norm_sub_le x (x-z)
    rw [sub_sub_cancel] at a
    exact a.trans (by gcongr)
  have h' := norm_add_le (x-z-y) y
  rw [sub_add_cancel] at h'
  linarith only [hcut,hy,ha,hη,h',ht,mul_le_mul_of_nonneg_right h he,
    mul_le_mul_of_nonneg_left hu (norm_nonneg (x-z))]

#print axioms physical_average_bound
#print axioms physical_transfer
#print axioms absorb
end Rate
end Work2.Arithmetic
