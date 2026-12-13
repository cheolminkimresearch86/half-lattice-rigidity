module

public import Work2.W9ExplicitAssembly
public import Work2.W9SignedPhysical
public import Work2.W13PrimeOrdinary

@[expose] public section

/-! Pointwise transfer from the translated explicit formula to arbitrary
ordinary products. The envelope is the same physical cell weight used for
the nonlinear unfolding estimate. The arithmetic bandwidth is not doubled. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped FourierTransform Topology ContDiff
namespace Work2.Arithmetic
open W10
variable {A : Type*}

theorem norm_prod_difference_bound (s : Finset A) (f g : A → ℂ)
    {D ε : ℝ} (hd : 1 ≤ D) (he : 0 ≤ ε)
    (hf : ∀ i, ‖f i‖ ≤ D) (hg : ∀ i, ‖g i‖ ≤ D) (h : ∀ i, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s,f i) - ∏ i ∈ s,g i‖ ≤ (s.card:ℝ) * ε * D ^ s.card := by
  classical
  have hd₀ : 0 ≤ D := zero_le_one.trans hd
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi]
    let F := ∏ j ∈ s,f j
    let G := ∏ j ∈ s,g j
    have hG : ‖G‖ ≤ D^s.card := by
      rw [show G = _ from rfl,norm_prod]
      exact (Finset.prod_le_prod₀ (fun i _ => norm_nonneg (g i)) (fun j _ => hg j)).trans_eq (prod_const _)
    calc
      _ = ‖f i * (F-G) + (f i-g i)*G‖ := by dsimp [F,G]; congr 1; ring
      _ ≤ ‖f i‖ * ‖F-G‖ + ‖f i-g i‖ * ‖G‖ := by
        rw [←norm_mul,←norm_mul]; exact norm_add_le _ _
      _ ≤ D * ((s.card:ℝ)*ε*D^s.card) + ε * D^s.card :=
        add_le_add (mul_le_mul (hf i) ih (norm_nonneg _) hd₀)
          (mul_le_mul (h i) hG (norm_nonneg _) he)
      _ ≤ _ := by
        rw [Nat.cast_add,Nat.cast_one,pow_succ]
        nlinarith only [mul_nonneg (mul_nonneg he (pow_nonneg hd₀ s.card)) (sub_nonneg.mpr hd)]

theorem physicalZeroStatistic_measurable (h : normalizedCounting) (g : SchwartzMap ℝ ℂ)
    {T : ℝ} (ht : 1 < T) : Measurable (fun s => physicalZeroStatistic h g s T) := by
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset FullSigned))
    (f := fun S s => ∑ p ∈ S,g ((Real.log T/(2*Real.pi))*(fullSignedHeight h p-s)))
  · intro S
    exact Finset.measurable_sum _ (fun p _ => g.continuous.measurable.comp
      (measurable_const.mul (measurable_const.sub measurable_id)))
  · exact tendsto_pi_nhds.mpr fun s => (physical_zero_summable h g (Real.log_pos ht) s).hasSum

def physicalMass (h : normalizedCounting) (T s : ℝ) :=
  ∑' p, polyWeight (linearLocation h T s p)

theorem physicalMass_nonneg (h : normalizedCounting) (T s : ℝ) : 0 ≤ physicalMass h T s :=
  tsum_nonneg (fun _ => polyWeight_nonneg _)

theorem physicalZeroStatistic_mass (h : normalizedCounting) (g : SchwartzMap ℝ ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 1 < T → ∀ s : ℝ,
      ‖physicalZeroStatistic h g s T‖ ≤ K * physicalMass h T s := by
  let K : ℝ := 2^4*(Finset.Iic (4,0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g
  refine ⟨K, mul_nonneg (by norm_num) (apply_nonneg _ _), ?_⟩
  intro T ht s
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
  change ‖g x‖ ≤ K*(1/(1+|x|)^4)
  rw [mul_one_div,le_div_iff₀ (by positivity)]
  have hp := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(4,0)) (k:=4) (n:=0) le_rfl le_rfl g x
  simpa only [K,Real.norm_eq_abs,norm_iteratedFDeriv_zero,mul_comm] using hp

def physicalPrimeApprox (g : SchwartzMap ℝ ℂ) (T s : ℝ) :=
  (∫ x, g x) + primeSeries T (𝓕 (g : ℝ → ℂ)) s

variable [Fintype A]

theorem physical_ordinary_error (h : normalizedCounting) (he : TranslatedExplicitFormula h)
    (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ) (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ i, tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, Real.exp 7 ≤ T → ∀ s ∈ Set.Ioc T (2*T),
    ‖(∏ i, physicalZeroStatistic h (g i) s T) - ∏ i, physicalPrimeApprox (g i) T s‖ ≤
      K / Real.log T * (1 + physicalWeight h (Fintype.card A) T s) := by
  choose B hB hbound using fun i => physicalZeroStatistic_mass h (g i)
  choose C hC herr using fun i => he (g i) (b i) 1 2 (hb i) zero_lt_one (by norm_num) (hs i)
  let D := 1 + (∑ i,B i) + ∑ i,C i
  have hB₀ := sum_nonneg (s:=univ) fun i _ => hB i
  have hC₀ := sum_nonneg (s:=univ) fun i _ => hC i
  have hd : 1 ≤ D := by dsimp [D]; linarith
  have hd₀ := zero_le_one.trans hd
  let n := Fintype.card A
  refine ⟨(n:ℝ) * D * D ^ n, by positivity, ?_⟩
  intro T ht s hst
  have hT : 1 < T := by linarith [Real.add_one_le_exp (7:ℝ)]
  have hl : 1 ≤ Real.log T := by linarith [Real.log_le_log (Real.exp_pos _) ht,Real.log_exp 7]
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
    exact (herr i T ht s ⟨by simpa using hst.1.le,hst.2⟩).2
  have hsum (i : A) : B i + C i ≤ D := by
    dsimp [D]
    linarith [single_le_sum (s:=univ) (fun i _ => hB i) (mem_univ i),
      single_le_sum (s:=univ) (fun i _ => hC i) (mem_univ i)]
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

#print axioms physicalZeroStatistic_measurable
#print axioms physicalZeroStatistic_mass
#print axioms physical_ordinary_error
end Work2.Arithmetic
