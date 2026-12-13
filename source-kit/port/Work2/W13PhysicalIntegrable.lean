module
public import Work2.W13PhysicalProduct
@[expose] public section

/-! Local integrability and mean square bounds used to remove the smooth
height cutoff. The doubled order is applied to the positive envelope, never
to the bandwidth of the physical tests. -/
noncomputable section
open Finset Filter MeasureTheory Set
open scoped Topology
namespace Work2.Arithmetic
variable {A : Type*} [Fintype A]

theorem physical_product_mass (h : normalizedCounting) (g : A → SchwartzMap ℝ ℂ) :
    ∃ K : ℝ, 0≤K ∧ ∀ T : ℝ, 1<T → ∀ s : ℝ,
      ‖∏ i,physicalZeroStatistic h (g i) s T‖ ≤ K * physicalWeight h (Fintype.card A) T s := by
  choose C hC hh using fun i => physicalZeroStatistic_mass h (g i)
  refine ⟨∏ i,C i, prod_nonneg fun i _ => hC i, ?_⟩
  intro T ht s
  rw [norm_prod]
  have ha := prod_le_prod₀ (s:=Finset.univ) (fun i _ => norm_nonneg _) (fun i _ => hh i T ht s)
  rw [prod_mul_distrib,prod_const,card_univ] at ha
  exact ha

theorem integrable_physical_product (h : normalizedCounting) (g : A → SchwartzMap ℝ ℂ)
    {T : ℝ} (ht : 1<T) :
    IntegrableOn (fun x => ∏ i, physicalZeroStatistic h (g i) x T) (Ioc T (2*T)) := by
  obtain ⟨K,_,hK⟩ := physical_product_mass h g
  have hm : Measurable (fun x => ∏ i,physicalZeroStatistic h (g i) x T) :=
    Finset.measurable_prod _ (fun i _ => physicalZeroStatistic_measurable h (g i) ht)
  have hw := (physical_integrable h (0 : SchwartzMap (Model.Coordinates (Fintype.card A)) ℂ) ht).2
  exact (hw.const_mul K).mono' hm.aestronglyMeasurable (ae_of_all _ (hK T ht))

theorem dyadic_product_square (h : normalizedCounting) (g : A → SchwartzMap ℝ ℂ)
    (hm : UniformPhysicalMoment h (2*Fintype.card A)) :
    ∃ B : ℝ, 0≤B ∧ ∀ᶠ T : ℝ in atTop,
      IntegrableOn (fun x => ‖∏ i,physicalZeroStatistic h (g i) x T‖^2) (Ioc T (2*T)) ∧
      (∫ x in Ioc T (2*T), ‖∏ i,physicalZeroStatistic h (g i) x T‖^2) ≤ B*T := by
  obtain ⟨C,hC,hM⟩ := hm
  obtain ⟨K,_,hK⟩ := physical_product_mass h g
  refine ⟨K^2*C,by positivity,?_⟩
  filter_upwards [hM,eventually_gt_atTop (1:ℝ)] with T hc ht
  let n := Fintype.card A
  let f := fun x => ∏ i,physicalZeroStatistic h (g i) x T
  have hw := (physical_integrable h (0 : SchwartzMap (Model.Coordinates (2*n)) ℂ) ht).2
  have hb (s : ℝ) : ‖f s‖^2 ≤ K^2 * physicalWeight h (2*n) T s := by
    have hx := pow_le_pow_left₀ (norm_nonneg _) (hK T ht s) 2
    rw [mul_pow,physicalWeight,←pow_mul,mul_comm (Fintype.card A) 2] at hx
    exact hx
  have hi : IntegrableOn (fun s => ‖f s‖^2) (Ioc T (2*T)) := by
    apply (hw.const_mul (K^2)).mono' ((integrable_physical_product h g ht).1.norm.pow 2)
    filter_upwards with s
    change ‖‖f s‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity : 0≤‖f s‖^2)]
    exact hb s
  refine ⟨hi,(integral_mono hi (hw.const_mul (K^2)) hb).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (zero_lt_one.trans ht)).mp hc) (sq_nonneg _)

#print axioms integrable_physical_product
#print axioms dyadic_product_square
end Work2.Arithmetic
