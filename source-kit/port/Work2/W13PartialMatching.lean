module

public import Work2.W13FrequencyMoment

@[expose] public section

/-! Label subsets for ordinary moments. The complement of a selected set
contributes its means. The selected labels carry a centered frequency
moment, or equivalently the sum over their perfect matchings. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped FourierTransform Topology ContDiff
namespace Work2.Arithmetic

variable {A : Type*} {B : Type*}

def selectedIndex (s : Finset A) : Fin s.card ≃ ↥s :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm

def selectedFamily (s : Finset A) (f : A → B) (j : Fin s.card) : B :=
  f (selectedIndex s j).val

theorem prod_selectedFamily (s : Finset A) (f : A → ℂ) :
    (∏ j, selectedFamily s f j) = ∏ i ∈ s, f i := by
  exact ((selectedIndex s).prod_comp (fun i : s => f i.val)).trans (prod_attach _ _)

theorem sum_selectedFamily (s : Finset A) (f : A → ℝ) :
    (∑ j, selectedFamily s f j) = ∑ i ∈ s, f i := by
  exact ((selectedIndex s).sum_comp (fun i : s => f i.val)).trans (sum_attach _ _)

variable [Fintype A] [DecidableEq A]

def addSingletons (c : A → ℂ) (m : Finset A → ℂ) : ℂ :=
  ∑ s, (∏ i ∈ sᶜ, c i) * m s

def partialMatchingSum (c : A → ℂ) (G : A → ℝ → ℂ) : ℂ :=
  addSingletons c (fun s => mixedWick (selectedFamily s G))

def sineOrdinaryFrequencyMoment (c : A → ℂ) (G : A → ℝ → ℂ) : ℂ :=
  addSingletons c (fun s => sineFrequencyMoment (selectedFamily s G))

omit [DecidableEq A] in
theorem selected_strict (s : Finset A) (b : A → ℝ) (hb : ∀ i, 0 ≤ b i)
    (ht : ∑ i,b i < 2) : ∑ j,selectedFamily s b j < 2 := by
  rw [sum_selectedFamily]
  exact lt_of_le_of_lt (sum_le_univ_sum_of_nonneg hb) ht

theorem sine_ordinary_frequency_wick (b : A → ℝ) (c : A → ℂ) (G : A → ℝ → ℂ)
    (hb : ∀ i, 0 ≤ b i) (ht : ∑ i,b i < 2)
    (hs : ∀ i, Function.support (G i) ⊆ Set.Icc (-b i) (b i)) :
    sineOrdinaryFrequencyMoment c G = partialMatchingSum c G := by
  unfold sineOrdinaryFrequencyMoment partialMatchingSum
  apply congrArg (addSingletons c)
  funext s
  exact sine_frequency_wick (selectedFamily s b) (selectedFamily s G)
    (fun j => hb _) (selected_strict s b hb ht) (fun j => hs _)

/-- A finite identity, prior to any limiting argument. Centered labels
range over the entire powerset including the empty subset. -/
theorem prod_add_singletons (c p : A → ℂ) :
    (∏ i, (c i + p i)) = addSingletons c (fun s => ∏ i ∈ s,p i) := by
  simp_rw [add_comm (c _) (p _)]
  rw [Fintype.prod_add]
  exact sum_congr rfl fun s _ => mul_comm _ _

theorem integrable_smoothed_product {T : ℝ} (hT : T ≠ 0)
    {h : ℝ → ℂ} (hh : Continuous h) (hc : HasCompactSupport h)
    {p : ℝ → ℂ} (hp : Continuous p) :
    Integrable (fun x => h (x/T) * p x) := by
  apply ((hh.comp (continuous_id.div_const T)).mul hp).integrable_of_hasCompactSupport
  have hs : HasCompactSupport (fun x => h (x/T)) := by
    refine HasCompactSupport.intro (K := (fun x => x*T) '' tsupport h)
      (hc.image (continuous_id.mul continuous_const)) ?_
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun he => hx ⟨x/T,he,div_mul_cancel₀ x hT⟩)
  exact hs.mul_right

theorem smoothed_prod_add_singletons (c : A → ℂ) (p : A → ℝ → ℂ)
    {T : ℝ} (hT : T ≠ 0) {h : ℝ → ℂ} (hh : Continuous h) (hc : HasCompactSupport h)
    (hp : ∀ i, Continuous (p i)) :
    (T:ℂ)⁻¹ * (∫ x : ℝ, h (x/T) * ∏ i, (c i + p i x)) =
    addSingletons c (fun s => (T:ℂ)⁻¹ * (∫ x : ℝ, h (x/T) * ∏ i ∈ s,p i x)) := by
  let q (s : Finset A) (x : ℝ) := h (x/T) * ∏ i ∈ s,p i x
  let d (s : Finset A) := ∏ i ∈ sᶜ,c i
  have hi (s : Finset A) : Integrable (q s) :=
    integrable_smoothed_product hT hh hc (continuous_finsetProd _ (fun i _ => hp i))
  have he (x : ℝ) : h (x/T) * ∏ i, (c i + p i x) = ∑ s,d s * q s x := by
    rw [prod_add_singletons c (fun i => p i x),addSingletons,mul_sum]
    exact sum_congr rfl fun s _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun s _ => (hi s).const_mul (d s)),mul_sum,addSingletons]
  apply sum_congr rfl
  intro s _
  rw [integral_const_mul]
  exact mul_left_comm _ _ _

#print axioms sine_ordinary_frequency_wick
#print axioms smoothed_prod_add_singletons
end Work2.Arithmetic
