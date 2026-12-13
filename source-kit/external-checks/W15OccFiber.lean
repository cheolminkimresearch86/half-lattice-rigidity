module
public import Work2.W13FiberBundle
import all Work2.W13FiberBundle
public import Work2.W14BumpRate
@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! The common-width and decay budgets are preserved by every identification
of labels. In each fiber, one factor supplies all decay and the other
factors have absolute value at most one. -/
noncomputable section
open MeasureTheory SchwartzMap Finset Classical
open scoped FourierTransform
namespace Work2.Arithmetic

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

theorem uniform_fiber_bundle (q : A → B) (hq : Function.Surjective q)
    (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ) {K : ℝ}
    (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ i, tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i))
    (h1 : ∀ i x, ‖g i x‖ ≤ 1) (hk : ∀ i x, ‖g i x‖ ≤ K/(1+|x|)^4) :
    ∃ (d : B → ℝ) (f : B → SchwartzMap ℝ ℂ),
      (∀ i, 0 ≤ d i) ∧ (∑ i,d i) = ∑ i,b i ∧
      (∀ i, tsupport (𝓕 (f i : ℝ → ℂ)) ⊆ Set.Icc (-d i) (d i)) ∧
      (∀ i x, ‖f i x‖ ≤ 1) ∧ (∀ i x, ‖f i x‖ ≤ K/(1+|x|)^4) ∧
      ∀ y : B → ℝ, (∏ i, f i (y i)) = ∏ i, g i (y (q i)) := by
  let d := fun c => ∑ i : {i // q i = c}, b i.val
  have summed : ∑ c, d c = ∑ i, b i := Fintype.sum_fiberwise q b
  have hf (c : B) : ∃ f : SchwartzMap ℝ ℂ,
      (tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Set.Icc (-d c) (d c)) ∧
      ∀ t, f t = ∏ i : {i // q i = c}, g i.val t := by
    let e := (Fintype.equivFin {i // q i = c}).symm
    obtain ⟨i,hi⟩ := hq c
    obtain ⟨f,hf,hg⟩ := strict_diagonal (e.symm ⟨i,hi⟩) (fun j => b (e j).val)
      (fun j => g (e j).val) (fun j => hs (e j).val)
    have hd : (∑ j, b (e j).val) = d c := e.sum_comp (fun i => b i.val)
    rw [hd] at hf
    exact ⟨f,hf,fun t => (hg t).trans (e.prod_comp (fun i => g i.val t))⟩
  choose f hS he using hf
  refine ⟨d,f,fun _ => sum_nonneg (fun i _ => hb i.val),summed,hS,?_,?_,?_⟩
  · intro c x
    rw [he,norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h1 i.val x)
  · intro c x
    obtain ⟨i,hi⟩ := hq c
    let j : {i // q i = c} := ⟨i,hi⟩
    rw [he,norm_prod,←mul_prod_erase _ _ (mem_univ j)]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k _ => h1 k.val x))).trans (hk j.val x)
  · intro y
    rw [← Fintype.prod_fiberwise q (fun i => g i (y (q i)))]
    apply prod_congr rfl
    intro c _
    rw [he]
    apply prod_congr rfl
    intro i _
    rw [i.property]

theorem uniform_taper_bundle {n : ℕ} (q : Fin n → ℚ) (D : ℕ) (hd : 0<D) {K : ℝ}
    (hK : (Cutoffs.decayBudgetQ 4 (1/(D:ℚ)):ℝ) ≤ K) :
    ∃ (b : Fin n → ℝ) (g : Fin n → SchwartzMap ℝ ℂ),
      (∀ i, 0 ≤ b i) ∧ (∑ i,b i) = ((∑ i, (|q i|+1/(D:ℚ)) : ℚ):ℝ) ∧
      (∀ i, tsupport (𝓕 (g i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i)) ∧
      (∀ i x, ‖g i x‖ ≤ 1) ∧ (∀ i x, ‖g i x‖ ≤ K/(1+|x|)^4) ∧
      ∀ i x, g i x = modulation (q i) x*(Cutoffs.chi ((1/(D:ℝ))*x):ℂ) := by
  have ha : 0 < 1/(D:ℝ) := by positivity
  choose g hs he using fun i => taper_shift (q i) _ ha
  refine ⟨fun i => |(q i:ℝ)|+1/(D:ℝ),g,fun _ => add_nonneg (abs_nonneg _) ha.le,?_,hs,?_,?_,he⟩
  · push_cast
    rfl
  · intro i x
    rw [he,norm_mul,norm_modulation,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Cutoffs.chi_nonneg _)]
    exact Cutoffs.chi_le_one _
  · intro i x
    rw [he,norm_mul,norm_modulation,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Cutoffs.chi_nonneg _)]
    have hh := Cutoffs.chi_budget 4 (show 0 < (1/(D:ℚ)) by positivity) x
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] at hh
    exact hh.trans (div_le_div_of_nonneg_right hK (by positivity))

#print axioms uniform_fiber_bundle
#print axioms uniform_taper_bundle
end Work2.Arithmetic
