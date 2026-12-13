module
public import Work2.W13SineOrders
@[expose] public section
noncomputable section
open Finset
namespace Work2.Arithmetic
variable {A : Type*} [DecidableEq A]

/-- Group Hunt-Dyson terms by the underlying set of labels. -/
theorem sine_prefix_by_size (s : Finset A) (x : A → ℝ) (k : ℕ) (hk : k+1≤s.card) :
    (∑ p ∈ labelOrders s, max 0 (((p.take (k+1)).map x).sum)) / (k+1:ℕ) =
    ∑ t ∈ s.powersetCard (k+1),
      max 0 (∑ i ∈ t, x i) * (t.card-1).factorial * (s \ t).card.factorial := by
  let g := fun p : List A => (p.take (k+1)).toFinset
  have hg (p) (hp : p ∈ labelOrders s) : g p ∈ s.powersetCard (k+1) := by
    apply mem_powersetCard.mpr
    refine ⟨?_,?_⟩
    · intro a ha
      rw [←(mem_labelOrders.mp hp).2]
      exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp ha))
    · exact ((labelOrders_length (labelOrders_cut hp (k+1)).1).symm.trans
        (by simp [labelOrders_length hp,Nat.min_eq_left hk]))
  have hv (p) (hp : p ∈ labelOrders s) :
      max 0 (((p.take (k+1)).map x).sum) = max 0 (∑ i ∈ g p, x i) := by
    exact congrArg (max (0:ℝ)) (List.sum_toFinset x
      (mem_labelOrders.mp (labelOrders_cut hp (k+1)).1).1).symm
  rw [sum_congr rfl hv,←sum_fiberwise_of_maps_to' hg (fun t => max 0 (∑ i ∈ t,x i)),sum_div]
  apply sum_congr rfl
  intro t ht
  obtain ⟨hs,he⟩ := mem_powersetCard.mp ht
  have hc := card_prefix_orders hs
  rw [he] at hc
  rw [sum_const,nsmul_eq_mul]
  unfold g
  rw [hc,he,Nat.add_sub_cancel,Nat.factorial_succ]
  push_cast
  field_simp

theorem sine_prefix_sum (s : Finset A) (x : A → ℝ) :
    (∑ p ∈ labelOrders s, prefixPeak (p.map x)) =
      ∑ t ∈ s.powerset, max 0 (∑ i ∈ t,x i) * (t.card-1).factorial * (s \ t).card.factorial := by
  have h := sine_hunt_dyson s.toList x (k:=s.card) (by simp)
  have he (p) (hp : p ∈ labelOrders s) : prefixPeak ((p.take s.card).map x) = prefixPeak (p.map x) :=
    by rw [←labelOrders_length hp,List.take_length]
  unfold labelOrders at he ⊢
  rw [sum_congr rfl he] at h
  rw [h, sum_powerset,sum_range_succ']
  simp only [powersetCard_zero,sum_singleton,sum_empty,max_self,zero_mul,add_zero]
  apply sum_congr rfl
  intro i hi
  exact sine_prefix_by_size s x i (mem_range.mp hi)

theorem sine_range_sum [Fintype A] (x : A → ℝ) :
    (∑ p ∈ labelOrders univ, (prefixPeak (p.map x) + prefixPeak (p.map fun i => -x i))) =
      ∑ t : Finset A, |∑ i ∈ t,x i| * (t.card-1).factorial * tᶜ.card.factorial := by
  rw [sum_add_distrib,sine_prefix_sum,sine_prefix_sum,←sum_add_distrib,powerset_univ]
  apply sum_congr rfl
  intro t _
  rw [sum_neg_distrib,←add_mul,←add_mul,←compl_eq_univ_sdiff]
  congr 2
  rcases le_total 0 (∑ i ∈ t,x i) with h | h
  · rw [abs_of_nonneg h,max_eq_right h,max_eq_left (neg_nonpos.mpr h),add_zero]
  · rw [abs_of_nonpos h,max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_add]

#print axioms sine_range_sum
end Work2.Arithmetic
