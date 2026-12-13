module
public import Work2.W13SineOrders
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
/-! Reindexing full cycles by linear label orders with a marked initial label.
The permutation on a singleton contributes one order with positive sign. -/
noncomputable section
open Finset Classical
namespace Work2.Arithmetic
variable {B : Type*} [Fintype B] [DecidableEq B] {p : List B}

theorem formPerm_order_cycle (hp : p ∈ labelOrders univ) :
    p.formPerm.IsCycleOn Set.univ := by
  obtain ⟨hn,hu⟩ := mem_labelOrders.mp hp
  have h : {b | b ∈ p} = (Set.univ : Set B) := by
    ext b
    simp only [Set.mem_setOf_eq,←List.mem_toFinset,hu,mem_univ,Set.mem_univ]
  exact h ▸ hn.isCycleOn_formPerm

theorem formPerm_order_apply (hp : p ∈ labelOrders univ) (i : Fin p.length) :
    p.formPerm (p.get i) = p.get (finRotate p.length i) := by
  letI := i.neZero
  have h : (finRotate p.length i).val = (i.val+1)%p.length := by
    rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.add_mod_mod]
  simp only [List.get_eq_getElem, List.formPerm_apply_getElem _ (mem_labelOrders.mp hp).1,h]

private theorem formPerm_nodup_sign (p : List B) (hn : p.Nodup) :
    p.formPerm.sign = (-1 : ℤˣ) ^ (p.length-1) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b q =>
      have hab : a ≠ b := fun h => hn.notMem (by simp [h])
      rw [List.formPerm_cons_cons,map_mul,Equiv.Perm.sign_swap hab,ih hn.of_cons]
      simp only [List.length_cons,Nat.add_sub_cancel,pow_succ']

theorem formPerm_order_sign (hp : p ∈ labelOrders univ) :
    p.formPerm.sign = (-1 : ℤˣ) ^ (Fintype.card B-1) := by
  rw [formPerm_nodup_sign p (mem_labelOrders.mp hp).1,labelOrders_length hp,card_univ]

variable [Nonempty B]

private def firstLabel (hp : p ∈ labelOrders univ) : B :=
  p[0]'(by rw [labelOrders_length hp,card_univ]; exact Fintype.card_pos)

private theorem order_get_pow (hp : p ∈ labelOrders univ) (i : ℕ) (hi : i < p.length) :
    (p.formPerm ^ i) (firstLabel hp) = p[i] := by
  unfold firstLabel
  rw [List.formPerm_pow_apply_getElem _ (mem_labelOrders.mp hp).1]
  simp [Nat.mod_eq_of_lt hi]

private def cycleList (σ : Equiv.Perm B) (b : B) : List B :=
  List.ofFn (fun i : Fin (Fintype.card B) => (σ ^ i.val) b)

private theorem cycleList_order {σ : Equiv.Perm B} (hσ : σ.IsCycleOn Set.univ) (b : B) :
    cycleList σ b ∈ labelOrders univ := by
  have hc : σ.IsCycleOn (↑(univ : Finset B) : Set B) := by simpa using hσ
  have hinj := hc.injOn_pow_apply (mem_univ b)
  unfold cycleList
  apply mem_labelOrders.mpr
  constructor
  · apply List.nodup_ofFn_ofInjective
    intro i j h
    apply Fin.ext
    apply hinj _ _ h
    · simpa using i.isLt
    · simpa using j.isLt
  · apply eq_univ_of_forall
    intro a
    obtain ⟨i,hi,ha⟩ := hc.exists_pow_eq (mem_univ b) (mem_univ a)
    rw [card_univ] at hi
    exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨⟨i,hi⟩,ha⟩)

private theorem cycleList_first {σ : Equiv.Perm B} (hσ : σ.IsCycleOn Set.univ) (b : B) :
    firstLabel (cycleList_order hσ b) = b := by
  simp [firstLabel,cycleList]

private theorem cycleList_recovers {σ : Equiv.Perm B} (hσ : σ.IsCycleOn Set.univ) (b : B) :
    (cycleList σ b).formPerm = σ := by
  have hc : σ.IsCycleOn (↑(univ : Finset B) : Set B) := by simpa using hσ
  have hn := (mem_labelOrders.mp (cycleList_order hσ b)).1
  ext a
  obtain ⟨i,hi,ha⟩ := hc.exists_pow_eq (mem_univ b) (mem_univ a)
  rw [card_univ] at hi
  have hpow : ∀ k (hk : k < (cycleList σ b).length), (cycleList σ b)[k] = (σ ^ k) b := by
    intro k hk
    simp [cycleList]
  have hl : (cycleList σ b).length = Fintype.card B := List.length_ofFn
  have hia : i < (cycleList σ b).length := hl.symm ▸ hi
  rw [←ha,← hpow i hia,List.formPerm_apply_getElem _ hn,hpow,hpow,hl,←Equiv.Perm.mul_apply,←pow_succ']
  apply (hc.pow_apply_eq_pow_apply (mem_univ b)).mpr
  rw [card_univ]
  exact Nat.mod_modEq _ _

/-- Each unmarked full cycle occurs exactly once for each choice of initial label. -/
theorem sum_cycles_eq_orders (F : Equiv.Perm B → ℂ) :
    (∑ σ : {σ : Equiv.Perm B // σ.IsCycleOn Set.univ}, F σ.val) =
      (∑ p ∈ labelOrders univ, F p.formPerm) / Fintype.card B := by
  let C := {σ : Equiv.Perm B // σ.IsCycleOn Set.univ}
  have h : (∑ p ∈ labelOrders univ, F p.formPerm) =
      ∑ q : C × B, F q.1.val := by
    apply Finset.sum_bij (fun p hp => (⟨p.formPerm,formPerm_order_cycle hp⟩,firstLabel hp))
    · intros; exact mem_univ _
    · intro p hp q hq he
      have hs : p.formPerm = q.formPerm := congrArg (fun x : C × B => x.1.val) he
      have hb : firstLabel hp = firstLabel hq := congrArg Prod.snd he
      apply List.ext_getElem
      · rw [labelOrders_length hp,labelOrders_length hq]
      · intro i hi hi'
        rw [← order_get_pow hp i hi,←order_get_pow hq i hi',hs,hb]
    · rintro ⟨⟨σ,hσ⟩,b⟩ _
      refine ⟨cycleList σ b,cycleList_order hσ b,Prod.ext ?_ (cycleList_first hσ b)⟩
      exact Subtype.ext (cycleList_recovers hσ b)
    · intros; rfl
  rw [h,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum]
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)]

/-- The sign-weighted permutation sum becomes the cyclic average of the ordered integral. -/
theorem signed_cycle_order_sum (I : Equiv.Perm B → ℂ) (J : List B → ℂ)
    (h : ∀ p ∈ labelOrders (univ : Finset B), ∀ σ : Equiv.Perm B,
      (∀ i : Fin p.length, σ (p.get i) = p.get (finRotate p.length i)) → I σ = J p) :
    (∑ σ : {σ : Equiv.Perm B // σ.IsCycleOn Set.univ}, ((σ.val.sign:ℤ):ℂ)*I σ.val) =
      (∑ p ∈ labelOrders univ, J p) * (-1:ℂ)^(Fintype.card B-1) / Fintype.card B := by
  rw [sum_cycles_eq_orders (fun σ => ((σ.sign:ℤ):ℂ)*I σ),Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [formPerm_order_sign hp,h p hp _ (formPerm_order_apply hp), mul_comm]
  simp

#print axioms formPerm_order_cycle
#print axioms formPerm_order_apply
#print axioms formPerm_order_sign
#print axioms sum_cycles_eq_orders
#print axioms signed_cycle_order_sum
end Work2.Arithmetic
