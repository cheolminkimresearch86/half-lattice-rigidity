module
public import Work2.W13OccurrenceReference
public import Work2.W13FiberBundle
@[expose] public section

/-! Ordinary moments determine factorial correlations by triangular inversion
over equality partitions of the occurrence labels. Every proper quotient is
strictly smaller, with no loss of the aggregate Fourier bandwidth. -/
noncomputable section
open Finset Classical MeasureTheory Filter
open scoped FourierTransform Topology
namespace Work2.Arithmetic
local instance instOccLimPartition (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _
local instance instOccLimQuotient {A : Type*} [Finite A] (s : Setoid A) :
    Fintype (Quotient s) := Fintype.ofFinite _

def dyadicHasLimit (f : ℝ → ℝ → ℂ) (z : ℂ) : Prop :=
  (∀ T : ℝ, 1<T → IntegrableOn (f T) (Set.Ioc T (2*T))) ∧
  Tendsto (fun T : ℝ => (T:ℂ)⁻¹ * (∫ x in Set.Ioc T (2*T), f T x)) atTop (𝓝 z)

private theorem dyadicHasLimit.isolate {B : Type} [Fintype B] [DecidableEq B] (a : B)
    (f : B → ℝ → ℝ → ℂ) (z : B → ℂ) (g : ℝ → ℝ → ℂ)
    (eg : ∀ T : ℝ, 1<T → ∀ x, g T x = ∑ b, f b T x)
    (hg : dyadicHasLimit g (∑ b, z b))
    (ht : ∀ b, b ≠ a → dyadicHasLimit (f b) (z b)) : dyadicHasLimit (f a) (z a) := by
  let s := (Finset.univ : Finset B).erase a
  have hs (i : B) (hi : i ∈ s) := ht i (Finset.mem_erase.mp hi).1
  have he (T : ℝ) (hT : 1<T) : f a T = fun x => g T x - ∑ b ∈ s, f b T x := by
    funext x
    rw [eg T hT, ←Finset.add_sum_erase _ _ (Finset.mem_univ a), add_sub_cancel_right]
  have hi (T : ℝ) (hT : 1<T) :
      IntegrableOn (fun x => ∑ b ∈ s, f b T x) (Set.Ioc T (2*T)) :=
    integrable_finsetSum _ (fun b hb => (hs b hb).1 T hT)
  constructor
  · intro T hT
    rw [he T hT]
    exact (hg.1 T hT).sub (hi T hT)
  · have hw := hg.2.sub (tendsto_finsetSum s (fun b hb => (hs b hb).2))
    rw [←Finset.add_sum_erase _ z (Finset.mem_univ a), add_sub_cancel_right] at hw
    apply hw.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    simp only [he T hT,integral_sub (hg.1 T hT) (hi T hT),
      integral_finsetSum s (fun b hb => (hs b hb).1 T hT),mul_sub,Finset.mul_sum]

def physicalOrdinaryConverges (h : normalizedCounting) : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ), (∀ i,0 ≤ b i) → (∑ i,b i)<2 →
    (∀ i,tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i)) →
    Tendsto (fun T : ℝ => (T:ℂ)⁻¹ * (∫ x in Set.Ioc T (2*T), ∏ i,physicalZeroStatistic h (g i) x T))
      atTop (𝓝 (∑ d : SineDiagram A, sineDiagramIntegral (fun i => (g i : ℝ → ℂ)) d))

set_option maxHeartbeats 900000 in
theorem physical_factorial_of_ordinary (h : normalizedCounting) (hord : physicalOrdinaryConverges h)
    (n : ℕ) : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A], Fintype.card A = n →
    ∀ (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ), (∀ i,0 ≤ b i) → (∑ i,b i)<2 →
    (∀ i,tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i)) →
    dyadicHasLimit (physicalFactorial h g) (sineFactorialValue g) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ _ hcard b g hb ht hs
    rw [← sineDiagonalValue_bot, show physicalFactorial h g = physicalDiagonal h g ⊥ from
      funext fun T => funext fun s => (physicalDiagonal_bot h g T s).symm]
    refine dyadicHasLimit.isolate ⊥ (physicalDiagonal h g) (sineDiagonalValue g)
      (fun T x => ∏ i, physicalZeroStatistic h (g i) x T)
      (fun _ hT x => physical_ordinary_partition h g hT x) ?_ ?_
    · rw [sineDiagonalValue_sum]
      exact ⟨fun _ hT => integrable_physical_product h g hT, hord A b g hb ht hs⟩
    · intro r hr
      have hlt : Fintype.card (Quotient r) < n := hcard ▸ occurrence_quotient_lt hr
      obtain ⟨d,f,hd,ht',hs',he⟩ :=
        strict_fiber_bundle (Quotient.mk r) Quotient.mk_surjective b g hb ht hs
      obtain ⟨hp,hv⟩ := physical_sine_collapse h g r f he
      rw [hp,hv]
      have : Nonempty (Quotient r) := ⟨Quotient.mk r (Classical.arbitrary A)⟩
      exact ih _ hlt (Quotient r) rfl d f hd ht' hs'

theorem physical_tensor_of_ordinary (h : normalizedCounting) (hord : physicalOrdinaryConverges h)
    {n : ℕ} (hn : 0<n) (F : SchwartzMap (Model.Coordinates n) ℂ) (hf : TensorProbe F) :
    Tendsto (physicalTest h F) atTop (𝓝 (sineTest F)) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨b,g,hb,ht,hs,he⟩ := tensorProbe_bundle F hf
  have hw := (physical_factorial_of_ordinary h hord n (Fin n) (Fintype.card_fin n)
    b g hb ht hs).2
  rw [sineFactorialValue_eq_sineTest g F he] at hw
  apply hw.congr'
  filter_upwards with T
  simp only [physicalTest,physicalFactorial_eq_tuple h g F he,div_eq_inv_mul]

#print axioms physical_factorial_of_ordinary
#print axioms physical_tensor_of_ordinary
end Work2.Arithmetic
