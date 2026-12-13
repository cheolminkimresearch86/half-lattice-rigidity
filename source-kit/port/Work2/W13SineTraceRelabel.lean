module

public import Work2.W13SineTraceConnected
public import Work2.W13SineOrderCycles

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Identification of the signed sum of all full-cycle permutation traces
with the linear-order presentation. Invariance under renaming the quotient
blocks follows from the finite-set formula for the order average. -/

noncomputable section
open MeasureTheory Finset Classical
namespace Work2.Arithmetic
open Model
variable {n : ℕ} {B C : Type*} [Fintype B] [Fintype C]

theorem sine_signed_physical_average [Nonempty B] (b : Fin (n+1) → B)
    (F : SchwartzMap (Coordinates (n+1)) ℂ) :
    (∑ σ : {σ : Equiv.Perm B // σ.IsCycleOn Set.univ}, ((σ.val.sign:ℤ):ℂ) *
      ∫ y : B → ℝ, F (y ∘ b) * ∏ c, (sineKernel (y (σ.val c)-y c):ℂ)) =
      sinePhysicalAverage b F := by
  unfold sinePhysicalAverage
  apply signed_cycle_order_sum (fun σ => ∫ y : B → ℝ, F (y ∘ b) *
    ∏ c, (sineKernel (y (σ c)-y c):ℂ)) (sinePhysicalOrder b F)
  intro p hp σ hσ
  have hall : ∀ x : B, x ∈ p := fun x =>
    List.mem_toFinset.mp (by rw [(mem_labelOrders.mp hp).2]; exact mem_univ x)
  let e : Fin p.length ≃ B := (mem_labelOrders.mp hp).1.getEquivOfForallMemList _ hall
  unfold sinePhysicalOrder
  apply integral_congr_ae
  filter_upwards with y
  rw [← Equiv.prod_comp e (fun c => (sineKernel (y (σ c) - y c) : ℂ))]
  simp only [show (e : Fin p.length → B) = p.get from rfl, hσ]

theorem sine_order_average_relabel [Nonempty B] [Nonempty C] (e : B ≃ C) (x : C → ℝ) :
    sineOrderAverage (x ∘ e) = sineOrderAverage x := by
  rw [sine_order_decompose, sine_order_decompose, Fintype.card_congr e]
  congr 1
  apply Fintype.sum_equiv e.finsetCongr
  intro s
  simp only [Equiv.finsetCongr_apply, Finset.sum_map, Equiv.coe_toEmbedding, Function.comp_apply,
    Finset.card_compl, Finset.card_map, Fintype.card_congr e]

theorem sine_physical_average_relabel (e : B ≃ C) (b : Fin (n+1) → B)
    (onto : Function.Surjective b) (F : SchwartzMap (Coordinates (n+1)) ℂ) (hF : StrictTest F) :
    sinePhysicalAverage b F = sinePhysicalAverage (e ∘ b) F := by
  have : Nonempty B := ⟨b 0⟩
  have : Nonempty C := ⟨e (b 0)⟩
  rw [(sine_physical_average b onto F hF).2,
      (sine_physical_average (e ∘ b) (e.surjective.comp onto) F hF).2]
  apply integral_congr_ae
  filter_upwards with u
  have h (x : Coordinates (n+1)) : sineBlockSum b x = sineBlockSum (e ∘ b) x ∘ e := by
    funext c
    simp only [sineBlockSum, Function.comp_apply, e.injective.eq_iff]
  rw [h, sine_order_average_relabel]

def sinePartitionPullback {A D : Type*} (e : A ≃ D) : Setoid D ≃ Setoid A where
  toFun s := Setoid.comap e s
  invFun t := Setoid.comap e.symm t
  left_inv s := by
    apply Setoid.ext
    intro a b
    change s (e (e.symm a)) (e (e.symm b)) ↔ s a b
    simp only [e.apply_symm_apply]
  right_inv t := by
    apply Setoid.ext
    intro a b
    change t (e.symm (e a)) (e.symm (e b)) ↔ t a b
    simp only [e.symm_apply_apply]

#print axioms sine_signed_physical_average
#print axioms sine_order_average_relabel
#print axioms sine_physical_average_relabel
end Work2.Arithmetic
