module

public import W15OccBase
public import W15OccFiber
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! Quantitative triangular inversion over partitions of occurrence labels.
An induction on the maximum admissible cardinality permits the same
bandwidth and envelope in every subproblem. -/
noncomputable section
open Finset Classical MeasureTheory
open scoped FourierTransform
namespace Work2.Arithmetic
local instance instOccQPartition (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _
local instance instOccQQuotient {A : Type*} [Finite A] (s : Setoid A) :
    Fintype (Quotient s) := Fintype.ofFinite _

theorem occ_partition_bound (A : Type) [Fintype A] (h : Fintype.card A ≤ 4) :
    Fintype.card (Setoid A) ≤ 2^16 := by
  let p : Setoid A → Set (A × A) := fun r => {x | r.r x.1 x.2}
  have hp : Function.Injective p := by
    intro r s he
    apply Setoid.ext
    intro i j
    change (i,j) ∈ p r ↔ (i,j) ∈ p s
    rw [he]
  refine (Fintype.card_le_of_injective p hp).trans ?_
  rw [Fintype.card_set,Fintype.card_prod]
  exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul h h)

private theorem isolate_rate {B : Type} [Fintype B] [DecidableEq B] (a : B)
    (hc : Fintype.card B ≤ 2^16) {τ T : ℝ} (hτ : 0≤τ) (k : ℕ)
    (f : B → ℝ → ℂ) (z : B → ℂ) (g : ℝ → ℂ)
    (eg : ∀ x, g x = ∑ b, f b x)
    (hi : IntegrableOn g (Set.Ioc T (2*T)))
    (hg : ‖(T:ℂ)⁻¹ * (∫ x in Set.Ioc T (2*T), g x) - ∑ b, z b‖ ≤ τ)
    (ht : ∀ b, b ≠ a → IntegrableOn (f b) (Set.Ioc T (2*T)) ∧
      ‖(T:ℂ)⁻¹ * (∫ x in Set.Ioc T (2*T), f b x) - z b‖ ≤ (1+2^16:ℝ)^k*τ) :
    IntegrableOn (f a) (Set.Ioc T (2*T)) ∧
      ‖(T:ℂ)⁻¹ * (∫ x in Set.Ioc T (2*T), f a x) - z a‖ ≤ (1+2^16:ℝ)^(k+1)*τ := by
  let s := (Finset.univ : Finset B).erase a
  have hs (i : B) (hi : i ∈ s) := ht i (Finset.mem_erase.mp hi).1
  have he : f a = fun x => g x - ∑ b ∈ s, f b x := by
    funext x
    rw [eg x, ←Finset.add_sum_erase _ _ (Finset.mem_univ a), add_sub_cancel_right]
  have hu : IntegrableOn (fun x => ∑ b ∈ s, f b x) (Set.Ioc T (2*T)) :=
    integrable_finsetSum _ (fun b hb => (hs b hb).1)
  refine ⟨by rw [he]; exact hi.sub hu, ?_⟩
  let E (b : B) := (T:ℂ)⁻¹ * (∫ x in Set.Ioc T (2*T), f b x) - z b
  have hsum : ‖∑ b ∈ s, E b‖ ≤ (2:ℝ)^16*((1+2^16:ℝ)^k*τ) := by
    have hb : (s.card:ℝ) ≤ (2:ℝ)^16 := by
      exact_mod_cast ((card_le_univ s).trans hc)
    refine (norm_sum_le_of_le s (n:=fun _ => (1+2^16:ℝ)^k*τ)
      (fun b h => (hs b h).2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  have hw : (T:ℂ)⁻¹ * (∫ x in Set.Ioc T (2*T), f a x) - z a =
      ((T:ℂ)⁻¹ * (∫ x in Set.Ioc T (2*T), g x) - ∑ b, z b) - ∑ b ∈ s,E b := by
    rw [←Finset.add_sum_erase _ z (Finset.mem_univ a)]
    simp only [he,integral_sub hi hu,integral_finsetSum s (fun b hb => (hs b hb).1),
      mul_sub,Finset.mul_sum,E,sum_sub_distrib]
    dsimp [s]
    ring
  rw [hw]
  refine (_root_.norm_sub_le _ _).trans ((add_le_add hg hsum).trans ?_)
  have h1 : 1 ≤ (1+2^16:ℝ)^k := one_le_pow₀ (by norm_num)
  rw [pow_succ _ k]
  nlinarith [mul_le_mul_of_nonneg_right h1 hτ]

set_option maxHeartbeats 1200000 in
theorem physical_factorial_error (h : normalizedCounting) {Δ K τ T : ℝ} (hδ : Δ<2)
    (hτ : 0≤τ) (ht : 1<T) (hord : OrdinaryTolerance h Δ K τ T)
    (k : ℕ) (hk : k≤4) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A], Fintype.card A ≤ k →
    ∀ (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ),
      (∀ i, 0 ≤ b i) → (∑ i,b i) ≤ Δ →
      (∀ i,tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i)) →
      (∀ i x, ‖g i x‖ ≤ 1) → (∀ i x, ‖g i x‖ ≤ K/(1+|x|)^4) →
      IntegrableOn (physicalFactorial h g T) (Set.Ioc T (2*T)) ∧
      ‖(T:ℂ)⁻¹ * (∫ x in Set.Ioc T (2*T), physicalFactorial h g T x) -
        sineFactorialValue g‖ ≤ (1+2^16:ℝ)^k*τ := by
  induction k with
  | zero =>
    intro A _ _ _ hcard
    exact absurd hcard (not_le.mpr Fintype.card_pos)
  | succ k ih =>
    intro A _ _ _ hcard b g hb hΔ hs h1 hK
    have h4 := hcard.trans hk
    rw [← sineDiagonalValue_bot, show physicalFactorial h g = physicalDiagonal h g ⊥ from
      funext fun T => funext fun s => (physicalDiagonal_bot h g T s).symm]
    refine isolate_rate ⊥ (occ_partition_bound A h4) hτ k (fun r => physicalDiagonal h g r T)
      (sineDiagonalValue g) (fun x => ∏ i, physicalZeroStatistic h (g i) x T)
      (physical_ordinary_partition h g ht) (integrable_physical_product h g ht) ?_ ?_
    · rw [sineDiagonalValue_sum,sine_ordinary_moment b g hb (hΔ.trans_lt hδ) hs]
      exact hord A h4 b g hb hΔ hs h1 hK
    · intro r hr
      have hlt : Fintype.card (Quotient r) ≤ k :=
        Nat.le_of_lt_succ ((occurrence_quotient_lt hr).trans_le hcard)
      obtain ⟨d,f,hd,hw,hs',h1',hK',he⟩ :=
        uniform_fiber_bundle (Quotient.mk r) Quotient.mk_surjective b g hb hs h1 hK
      obtain ⟨hp,hv⟩ := physical_sine_collapse h g r f he
      rw [hp,hv]
      have : Nonempty (Quotient r) := ⟨Quotient.mk r (Classical.arbitrary A)⟩
      exact ih (by omega) (Quotient r) hlt d f hd (hw.trans_le hΔ) hs' h1' hK'

#print axioms occ_partition_bound
#print axioms physical_factorial_error
end Work2.Arithmetic
