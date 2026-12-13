module

public import Work2.W13PhysicalUnsmooth
public import W15OccBase

@[expose] public section

/-! Uniform finite-height zero statistics. The scalar error and the
positive mass envelope are kept separate. -/
open Finset Filter MeasureTheory
open scoped FourierTransform Topology ContDiff
namespace Work2.Arithmetic
open W10

theorem explicit_zero_mass (h : normalizedCounting) (g : SchwartzMap ℝ ℂ)
    {K : ℝ} (hK : 0 ≤ K) (hg : ∀ x, ‖g x‖ ≤ K/(1+|x|)^4)
    {T : ℝ} (ht : 1<T) (s : ℝ) :
    ‖physicalZeroStatistic h g s T‖ ≤ K * physicalMass h T s := by
  have hl := Real.log_pos ht
  have hs := physical_weight_summable h hl s
  unfold physicalMass
  rw [←tsum_mul_left]
  apply (norm_tsum_le_tsum_norm (physical_zero_summable h g hl s).norm).trans
  apply Summable.tsum_le_tsum _ (physical_zero_summable h g hl s).norm (hs.mul_left K)
  intro p
  let x := linearLocation h T s p
  have he : (Real.log T/(2*Real.pi))*(fullSignedHeight h p-s)=x := by dsimp [x,linearLocation,physical];ring
  rw [he]
  exact (hg x).trans_eq (by rw [polyWeight,mul_one_div])

variable {A : Type*} [Fintype A]
theorem explicit_product_mass (h : normalizedCounting) (g : A → SchwartzMap ℝ ℂ)
    {K : ℝ} (hK : 0 ≤ K) (hg : ∀ i x, ‖g i x‖ ≤ K/(1+|x|)^4)
    {T : ℝ} (ht : 1<T) (s : ℝ) :
    ‖∏ i, physicalZeroStatistic h (g i) s T‖ ≤ K^(Fintype.card A) * physicalWeight h (Fintype.card A) T s := by
  rw [norm_prod]
  have ha := prod_le_prod₀ (s:=Finset.univ) (fun i _ => norm_nonneg _)
    (fun i _ => explicit_zero_mass h (g i) hK (hg i) ht s)
  rw [prod_const,card_univ,mul_pow] at ha
  exact ha

theorem explicit_product_error (h : normalizedCounting) (g : A → SchwartzMap ℝ ℂ)
    {K W T s : ℝ} (hK : 0 ≤ K) (hW : 0 ≤ W)
    (hg : ∀ i x, ‖g i x‖ ≤ K/(1+|x|)^4)
    (hT : 1<T) (hl : 1≤Real.log T)
    (herr : ∀ i, ‖physicalZeroStatistic h (g i) s T - (∫ x,g i x) -
        primeSeries T (𝓕 (g i : ℝ → ℂ)) s‖ ≤ W / Real.log T) :
    let n := Fintype.card A
    let D := 1+K+W
    ‖(∏ i, physicalZeroStatistic h (g i) s T) - ∏ i, physicalPrimeApprox (g i) T s‖ ≤
      (n:ℝ)*D*D^n/Real.log T * (1 + physicalWeight h n T s) := by
  let D := 1+K+W
  have hd : 1≤D := by unfold D; linarith
  have hd₀ := zero_le_one.trans hd
  let n := Fintype.card A
  let B := fun _ : A => K
  let C := fun _ : A => W
  have hB : ∀ i, 0≤B i := fun _ => hK
  have hC : ∀ i, 0≤C i := fun _ => hW
  have hp := zero_lt_one.trans_le hl
  let W := physicalMass h T s
  let R := max 1 W
  have hw : 0 ≤ W := physicalMass_nonneg _ _ _
  have hr : 1 ≤ R := le_max_left _ _
  have hr₀ := zero_le_one.trans hr
  let F := fun i => physicalZeroStatistic h (g i) s T
  let G := fun i => physicalPrimeApprox (g i) T s
  have hsub (i : A) : ‖F i - G i‖ ≤ C i / Real.log T := by
    unfold F G physicalPrimeApprox
    rw [←sub_sub]
    exact herr i
  have hsum (i : A) : B i + C i ≤ D := by dsimp [B,C,D];linarith
  have hbound (i : A) (T : ℝ) (ht : 1<T) (s : ℝ) := explicit_zero_mass h (g i) hK (hg i) ht s
  have hf (i : A) : ‖F i‖ ≤ B i*R :=
    (hbound i T hT s).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (hB i))
  have hg (i : A) : ‖G i‖ ≤ D*R := by
    have he' := (hsub i).trans (div_le_self (hC i) hl)
    have hg' := norm_sub_norm_le (G i) (F i)
    rw [norm_sub_rev] at hg'
    calc
      _ ≤ B i*R + C i*R := by linarith [hf i,mul_le_mul_of_nonneg_left hr (hC i)]
      _ ≤ _ := by rw [←add_mul]; exact mul_le_mul_of_nonneg_right (hsum i) hr₀
  have hh := norm_prod_difference_bound univ F G (one_le_mul_of_one_le_of_one_le hd hr)
    (div_nonneg hd₀ hp.le) (fun i => (hf i).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (hC i)).trans (hsum i)) hr₀)) hg
    (fun i => (hsub i).trans (div_le_div_of_nonneg_right
      ((le_add_of_nonneg_left (hB i)).trans (hsum i)) hp.le))
  have hpow : R^n ≤ 1 + W^n := by
    rcases le_total W 1 with hw'|hw'
    · simp only [R,max_eq_left hw',one_pow]; exact le_add_of_nonneg_right (pow_nonneg hw _)
    · simp only [R,max_eq_right hw']; exact le_add_of_nonneg_left zero_le_one
  refine hh.trans ?_
  change (n:ℝ)*(D/Real.log T)*(D*R)^n ≤ (n:ℝ)*D*D^n/Real.log T * (1+W^n)
  rw [mul_pow]
  calc
    _ = (n:ℝ)*D*D^n/Real.log T * R^n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)


theorem explicit_product_square (h : normalizedCounting) (g : A → SchwartzMap ℝ ℂ)
    {K M T : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hn : Fintype.card A ≤ 4)
    (hg : ∀ i x, ‖g i x‖ ≤ K/(1+|x|)^4) (ht : 1<T)
    (hc : physicalMeanWeight h (2*Fintype.card A) T ≤ M^(2*Fintype.card A)) :
    IntegrableOn (fun x => ‖∏ i,physicalZeroStatistic h (g i) x T‖^2) (Set.Ioc T (2*T)) ∧
      (∫ x in Set.Ioc T (2*T), ‖∏ i,physicalZeroStatistic h (g i) x T‖^2) ≤ (K*M)^8*T := by
  let n := Fintype.card A
  let f := fun x => ∏ i,physicalZeroStatistic h (g i) x T
  have hw := (physical_integrable h (0 : SchwartzMap (Model.Coordinates (2*n)) ℂ) ht).2
  have hb (s : ℝ) : ‖f s‖^2 ≤ (K^Fintype.card A)^2 * physicalWeight h (2*n) T s := by
    have hx := pow_le_pow_left₀ (norm_nonneg _) (explicit_product_mass h g (zero_le_one.trans hK) hg ht s) 2
    rw [mul_pow,physicalWeight,←pow_mul (∑' p, polyWeight (linearLocation h T s p)),mul_comm (Fintype.card A) 2] at hx
    exact hx
  have hi : IntegrableOn (fun s => ‖f s‖^2) (Set.Ioc T (2*T)) := by
    apply (hw.const_mul ((K^Fintype.card A)^2)).mono' ((integrable_physical_product h g ht).1.norm.pow 2)
    filter_upwards with s
    change ‖‖f s‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity : 0≤‖f s‖^2)]
    exact hb s
  refine ⟨hi,(integral_mono hi (hw.const_mul ((K^Fintype.card A)^2)) hb).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ (zero_lt_one.trans ht)).mp hc)
    (sq_nonneg _)).trans ?_
  rw [←mul_assoc,←pow_mul,mul_comm (Fintype.card A) 2,←mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hK hM)
    (by omega)) (by linarith)

#print axioms explicit_product_square
#print axioms explicit_product_error
end Work2.Arithmetic
