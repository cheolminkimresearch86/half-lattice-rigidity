module

public import Work2.W9PhysicalBudget
public import Work2.W9HeightChange
public import Work2.W10MomentFromTests

@[expose] public section

/-! The physical-height sum, its absolute convergence, and the nonlinear
unfolding error summed over all distinct occurrence tuples. -/
noncomputable section
open Finset Set MeasureTheory Filter
open scoped Topology
namespace Work2.Arithmetic
open Model W10

def physicalTuple {n : ℕ} (h : normalizedCounting) (F : SchwartzMap (Coordinates n) ℂ) (T s : ℝ) :=
  tupleSum (linearLocation h T s) F
def physicalTest {n : ℕ} (h : normalizedCounting) (F : SchwartzMap (Coordinates n) ℂ) (T : ℝ) :=
  (∫ s in Ioc T (2*T),physicalTuple h F T s)/(T:ℂ)
def physicalWeight (h : normalizedCounting) (n : ℕ) (T s : ℝ) :=
  (∑' p,polyWeight (linearLocation h T s p))^n

theorem physical_weight_summable (h : normalizedCounting) {T : ℝ} (hl : 0<Real.log T) (s : ℝ) :
    Summable (fun p => polyWeight (linearLocation h T s p)) :=
  ((physical_compact_budget h hl |s| (abs_nonneg s)).choose_spec s le_rfl).1

theorem physical_measurable {n : ℕ} (h : normalizedCounting) (F : SchwartzMap (Coordinates n) ℂ)
    {T : ℝ} (hl : 0<Real.log T) : Measurable (physicalTuple h F T) ∧ Measurable (physicalWeight h n T) := by
  letI : Countable (Fin n ↪ FullSigned) := DFunLike.coe_injective.countable
  obtain ⟨K,hK,hF⟩ := schwartz_product_decay F 4
  have hx (p : FullSigned) : Measurable (fun s => linearLocation h T s p) := by unfold linearLocation physical;fun_prop
  constructor
  · apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Fin n↪FullSigned)))
      (f:=fun t s => ∑ l∈t,F (fun i => linearLocation h T s (l i)))
    · exact fun t => Finset.measurable_sum _ (fun l _ => F.continuous.measurable.comp (Measurable.of_eval (fun i => hx (l i))))
    · exact tendsto_pi_nhds.mpr (fun s => (all_tuple_bound _ F hK hF (physical_weight_summable h hl s)).1.hasSum)
  · apply Measurable.pow_const
    apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset FullSigned))
      (f:=fun t s => ∑ p∈t,polyWeight (linearLocation h T s p))
    · intro t;apply Finset.measurable_sum;intro p _
      unfold polyWeight
      exact measurable_const.div ((measurable_const.add (continuous_abs.measurable.comp (hx p))).pow_const _)
    · exact tendsto_pi_nhds.mpr (fun s => (physical_weight_summable h hl s).hasSum)

theorem physical_integrable {n : ℕ} (h : normalizedCounting) (F : SchwartzMap (Coordinates n) ℂ)
    {T : ℝ} (ht : 1<T) : IntegrableOn (physicalTuple h F T) (Ioc T (2*T)) ∧
      IntegrableOn (physicalWeight h n T) (Ioc T (2*T)) := by
  letI : IsFiniteMeasure (volume.restrict (Ioc T (2*T))) := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hl := Real.log_pos ht
  obtain ⟨B,hB⟩ := physical_compact_budget h hl (2*T) (by linarith)
  obtain ⟨K,hK,hF⟩ := schwartz_product_decay F 4
  have hb (s) (hs : s∈Ioc T (2*T)) := hB s (by rw [abs_of_pos (by linarith [hs.1] : 0<s)];exact hs.2)
  have hM := physical_measurable h F hl
  constructor
  · apply (integrable_const (μ:=volume.restrict (Ioc T (2*T))) (K*B^n)).mono' hM.1.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (all_tuple_bound _ F hK hF (hb s hs).1).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (tsum_nonneg fun _ => polyWeight_nonneg _) (hb s hs).2 n) hK)
  · apply (integrable_const (μ:=volume.restrict (Ioc T (2*T))) (B^n)).mono' hM.2.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hn : 0 ≤ ∑' p, polyWeight (linearLocation h T s p) :=
      tsum_nonneg fun p => polyWeight_nonneg _
    rw [Real.norm_eq_abs,physicalWeight,abs_of_nonneg (pow_nonneg hn n)]
    exact pow_le_pow_left₀ hn (hb s hs).2 n

theorem tuple_unfolding_error {n : ℕ} (h : normalizedCounting) (F : SchwartzMap (Coordinates n) ℂ) :
    ∃ K : ℝ,0≤K ∧ ∀ T s : ℝ,4*Real.pi≤T → 7≤Real.log T → s∈Icc T (2*T) →
      ‖signedTuple h F (phi s)-physicalTuple h F T s‖ ≤ K/Real.log T * physicalWeight h n T s := by
  obtain ⟨K,hK,hU⟩ := schwartz_unfolding_error F
  obtain ⟨J,hJ,hF⟩ := schwartz_product_decay F 4
  refine ⟨K,hK,?_⟩
  intro T s hT hl hs
  have hlog : 0<Real.log T := by linarith
  let w := fun p => polyWeight (linearLocation h T s p)
  let e : (Fin n↪FullSigned)→(Fin n→FullSigned) := DFunLike.coe
  let z := fun p => fullSignedLocation h p-phi s
  let x := linearLocation h T s
  let G := fun (l : Fin n↪FullSigned) => F (fun i => z (l i))-F (fun i => x (l i))
  let g := fun q : Fin n→FullSigned => K/Real.log T * ∏ i,w (q i)
  have hw := physical_weight_summable h hlog s
  have hwz := ((polynomial_compact_budget h |phi s| (abs_nonneg _)).choose_spec _ le_rfl).1
  have hG (l) : ‖G l‖ ≤ g (e l) := by
    simpa only [G,z,x,g,e,w,fullSignedLocation_eq,linearLocation] using hU T s (fun i => fullSignedHeight h (l i)) hT hl hs
  have hprod := (tuple_product_sum w hw (fun _ => polyWeight_nonneg _) n).mul_left (K/Real.log T)
  have hin : Function.Injective e := DFunLike.coe_injective
  have hsub := hprod.summable.comp_injective hin
  have hGn := Summable.of_nonneg_of_le (fun l => norm_nonneg (G l)) hG hsub
  have h1 := (all_tuple_bound _ F hJ hF hwz).1
  have h2 := (all_tuple_bound _ F hJ hF hw).1
  change ‖(∑' l : Fin n↪FullSigned,F (fun i=>z (l i)))-(∑' l : Fin n↪FullSigned,F (fun i=>x (l i)))‖ ≤ _
  rw [←h1.tsum_sub h2]
  apply (norm_tsum_le_tsum_norm hGn).trans ((hGn.tsum_le_tsum hG hsub).trans ?_)
  change _≤K/Real.log T*(∑' p,w p)^n
  rw [←hprod.tsum_eq]
  exact Summable.tsum_le_tsum_of_inj e hin (fun _ _ => mul_nonneg (by positivity)
    (Finset.prod_nonneg fun _ _ => polyWeight_nonneg _)) (fun _ => le_rfl) hsub hprod.summable

#print axioms physical_integrable
#print axioms tuple_unfolding_error
end Work2.Arithmetic
