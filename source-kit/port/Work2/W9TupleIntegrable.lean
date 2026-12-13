module

public import Work2.W9TupleTail

@[expose] public section

/-! Absolute convergence, measurability and uniform size of translated
occurrence-factorial sums, without a choice of ordering of the labels. -/
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Topology
namespace Work2.Arithmetic
open Model

theorem all_tuple_bound {A : Type*} {n : ℕ} (x : A→ℝ) (F : SchwartzMap (Coordinates n) ℂ)
    {K : ℝ} (hK : 0≤K) (hF : ∀ z, ‖F z‖ ≤ K*∏ j,(1+‖z j‖)^(-(4:ℝ)))
    (hs : Summable (fun a => polyWeight (x a))) :
    Summable (fun l : Fin n↪A => F (fun i => x (l i))) ∧
    ‖tupleSum x F‖ ≤ K*(∑' a,polyWeight (x a))^n := by
  let w := fun a => polyWeight (x a)
  let g := fun q : Fin n→A => K*∏ i,w (q i)
  let E : (Fin n↪A)→(Fin n→A) := DFunLike.coe
  have hin : Function.Injective E := DFunLike.coe_injective
  have hw := tuple_product_sum w hs (fun _ => polyWeight_nonneg _) n
  have hg : HasSum g (K*(∑' a,w a)^n) := hw.mul_left K
  have hsub := hg.summable.comp_injective hin
  have he (y : ℝ) : (1+‖y‖)^(-(4:ℝ))=polyWeight y := by
    rw [Real.rpow_neg (by positivity),show (1+‖y‖)^(4:ℝ)=(1+‖y‖)^4 from Real.rpow_natCast _ 4,Real.norm_eq_abs]
    simp [polyWeight,one_div]
  have hb (l : Fin n↪A) : ‖F (fun i => x (l i))‖ ≤ g (E l) := by
    simpa only [g,E,w,he] using hF (fun i => x (l i))
  have hsn := Summable.of_nonneg_of_le (fun l => norm_nonneg _) hb hsub
  refine ⟨hsn.of_norm,(norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hb hsub).trans ?_)⟩
  rw [← hg.tsum_eq]
  exact Summable.tsum_le_tsum_of_inj E hin (fun q _ => mul_nonneg hK
    (Finset.prod_nonneg fun _ _ => polyWeight_nonneg _)) (fun _ => le_rfl) hsub hg.summable

theorem measurable_tuple {A : Type*} [Countable A] {n : ℕ} (x : A→ℝ)
    (F : SchwartzMap (Coordinates n) ℂ)
    (hs : ∀ u : ℝ,Summable (fun a => polyWeight (x a-u))) :
    Measurable (fun u : ℝ => tupleSum (fun a => x a-u) F) := by
  classical
  obtain ⟨K,hK,hF⟩ := schwartz_product_decay F 4
  letI : Countable (Fin n ↪ A) := DFunLike.coe_injective.countable
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Fin n↪A)))
    (f:=fun t u => ∑ l∈t,F (fun i => x (l i)-u))
  · intro t
    exact Finset.measurable_sum _ (fun l _ => F.continuous.measurable.comp
      (Measurable.of_eval fun i => measurable_const.sub measurable_id))
  · exact tendsto_pi_nhds.mpr (fun u => (all_tuple_bound _ F hK hF (hs u)).1.hasSum)

#print axioms all_tuple_bound
#print axioms measurable_tuple
end Work2.Arithmetic
