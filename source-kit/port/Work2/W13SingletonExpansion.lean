module
public import Work2.W13CenteredRelabel
public import Work2.W13SingletonOnly
public import Work2.W13RestrictEquiv
@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! Distinguish singleton blocks of an arbitrary label partition.
The subset of centered labels carries exactly its own frequency moment. -/
noncomputable section
open Finset Classical
namespace Work2.Arithmetic
local instance instSetoidExpansion (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _
local instance instQuotientExpansion {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _
variable {A : Type*} [Fintype A]

def centeredCost (G : A → ℝ → ℂ) (s : Setoid A) (c : Quotient s) :=
  sineCenteredBlock (fun i : LabelBlock s c => G i.val)

def meanCost (f : A → ℂ) (s : Setoid A) (c : Quotient s) :=
  if Fintype.card (LabelBlock s c) = 1 then ∏ i : LabelBlock s c, f i.val else (0:ℂ)

theorem fiber_width (b : A → ℝ) (hb : ∀ i, 0 ≤ b i) (ht : ∑ i,b i < 2)
    (s : Setoid A) (c : Quotient s) :
    (∑ i : LabelBlock s c, b i.val) < 2 := by
  have he : (∑ i : LabelBlock s c, b i.val) = ∑ j ∈ univ.image (fun i : LabelBlock s c => i.val), b j :=
    (sum_image (f:=b) (g:=fun i : LabelBlock s c => i.val) (fun _ _ _ _ he => Subtype.ext he)).symm
  rw [he]
  exact lt_of_le_of_lt (sum_le_univ_sum_of_nonneg hb) ht

theorem restrict_centered (G : A → ℝ → ℂ) (b : A → ℝ) (hb : ∀ i, 0 ≤ b i)
    (ht : ∑ i,b i < 2) (hs : ∀ i, Function.support (G i) ⊆ Set.Icc (-b i) (b i))
    (s : Setoid A) (S : Finset A) (U : Finset (Quotient s))
    (h : ∀ i : A, i ∈ S ↔ Quotient.mk s i ∈ U) :
    (∏ c, centeredCost (fun i : S => G i.val) (sineRestrict s S) c) = ∏ c ∈ U, centeredCost G s c := by
  rw [←show (∏ i : ↥U, centeredCost G s i.val) = ∏ i ∈ U, centeredCost G s i from prod_attach U _]
  apply Fintype.prod_equiv (restrictBlocks s S U h)
  intro c
  let d := (restrictBlocks s S U h c).val
  have hx : sineStrict (fun i : LabelBlock s d => G i.val) :=
    sineStrict_of_widths (fun i => b i.val) _ (fiber_width b hb ht s d) (fun i => hs i.val)
  exact sine_centered_relabel _ hx (restrictFiber s S U h c)

theorem restrict_mean (f : A → ℂ) (s : Setoid A) (S : Finset A) (U : Finset (Quotient s))
    (h : ∀ i : A, i ∈ S ↔ Quotient.mk s i ∈ U) :
    (∏ c, meanCost (fun i : S => f i.val) (sineRestrict s S) c) = ∏ c ∈ U, meanCost f s c := by
  rw [←show (∏ i : ↥U, meanCost f s i.val) = ∏ i ∈ U, meanCost f s i from prod_attach U _]
  apply Fintype.prod_equiv (restrictBlocks s S U h)
  intro c
  let e := restrictFiber s S U h c
  unfold meanCost
  rw [Fintype.card_congr e]
  congr 1
  exact e.prod_comp (fun i => f i.val)

theorem sine_singleton_expansion [da : DecidableEq A] (G : A → ℝ → ℂ) (f : A → ℂ)
    (b : A → ℝ) (hb : ∀ i, 0 ≤ b i) (ht : ∑ i,b i < 2)
    (hs : ∀ i, Function.support (G i) ⊆ Set.Icc (-b i) (b i)) :
    (∑ s : Setoid A, ∏ c : Quotient s, (centeredCost G s c + meanCost f s c)) =
    sineOrdinaryFrequencyMoment f G := by
  cases (Subsingleton.elim (fun a b : A => Classical.propDecidable (a=b) : DecidableEq A) da)
  let W : SineSides A → ℂ := fun q =>
    (∏ c, centeredCost (fun i : q.1 => G i.val) q.2.1 c) *
    (∏ c, meanCost (fun i : ↥(q.1ᶜ) => f i.val) q.2.2 c)
  calc
    _ = ∑ p : SineMarked A, W (sineSplitEquiv A p) := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro s _
      rw [Fintype.prod_add]
      apply sum_congr rfl
      intro U _
      let S := sinePicked s U
      have h : ∀ i, i ∈ S ↔ Quotient.mk s i ∈ U := mem_sinePicked s U
      have hc : ∀ i, i ∈ Sᶜ ↔ Quotient.mk s i ∈ Uᶜ := by simp only [mem_compl,h,implies_true]
      exact (congrArg₂ (· * ·) (restrict_centered G b hb ht hs s S U h)
        (restrict_mean f s Sᶜ Uᶜ hc)).symm
    _ = ∑ q : SineSides A, W q := (sineSplitEquiv A).sum_comp W
    _ = _ := by
      rw [Fintype.sum_sigma,sineOrdinaryFrequencyMoment,addSingletons]
      apply sum_congr rfl
      intro S _
      rw [Fintype.sum_prod_type,←centered_selected G S b hb ht hs,←show (∏ i : ↥(Sᶜ), f i.val) = ∏ i ∈ Sᶜ, f i from prod_attach Sᶜ f]
      rw [←singleton_total (fun i : ↥(Sᶜ) => f i.val),mul_comm,sum_mul]
      apply sum_congr rfl
      intro t _
      rw [mul_sum]
      rfl

#print axioms sine_singleton_expansion
end Work2.Arithmetic
