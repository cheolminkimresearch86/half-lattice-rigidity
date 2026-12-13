module

public import Work2.PeriodPairs
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-! Exact endpoint bookkeeping for ordered distinct occurrences and arbitrary gap sets.
The finite outer family may contain all positive labels up to V+M. No information
about more distant partners is used by a gap test supported on [-M,M]. -/
noncomputable section
open Finset Set Classical
namespace Work2.Periodization

variable {ι : Type*} [DecidableEq ι]

def sharpPairs (I J : Finset ι) (y : ι → ℝ) (s : Set ℝ) (shift : ℝ) (same : Bool) :
    Finset (ι × ι) :=
  (I.product J).filter fun p => (same = false ∨ p.1 ≠ p.2) ∧ y p.2 - y p.1 + shift ∈ s

def strip (I : Finset ι) (y : ι → ℝ) (a b : ℝ) := I.filter fun i => y i ∈ Icc a b

theorem wrap_count {I : Finset ι} (y : ι → ℝ) {s : Set ℝ} {M V : ℝ}
    (hI : ∀ i ∈ I, y i ∈ Ioc 0 V) (hs : ∀ u ∈ s, |u| ≤ M) (hM : 0 ≤ M) (hV : 2*M<V)
    {k : ℤ} (hk : k≠0) :
    (sharpPairs I I y s (k*V) false).card ≤ (strip I y (V-M) V).card * (strip I y 0 M).card := by
  let A := strip I y (V-M) V
  let B := strip I y 0 M
  let f (p : ι × ι) := if k=1 then p else p.swap
  have hm (p : ι × ι) (hp : p ∈ sharpPairs I I y s (k*V) false) : f p ∈ A.product B := by
    obtain ⟨hp',hg⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp'
    obtain h|h := wrap_localization (hI _ hi) (hI _ hj) hM hV hk (hs _ hg.2)
    · rw [show f p = p by simp [f,h.1]]
      apply Finset.mem_product.mpr
      simp only [A,B,strip,Finset.mem_filter]
      exact ⟨⟨hi,h.2.1,(hI _ hi).2⟩,hj,(hI _ hj).1.le,h.2.2⟩
    · have hn : k ≠ 1 := by omega
      rw [show f p = p.swap by simp [f,hn]]
      apply Finset.mem_product.mpr
      simp only [A,B,strip,Finset.mem_filter,Prod.fst_swap,Prod.snd_swap]
      exact ⟨⟨hj,h.2.2,(hI _ hj).2⟩,hi,(hI _ hi).1.le,h.2.1⟩
  have hf : Function.Injective f := by by_cases hk' : k=1 <;> simp [f,hk',Function.Injective]
  have hcard := Finset.card_le_card_of_injOn f hm hf.injOn
  exact hcard.trans_eq (Finset.card_product A B)

/-- The true partners omitted at the upper endpoint lie in [V,V+M] and
their base-period anchors lie in [V-M,V]. -/
theorem missing_count (I J : Finset ι) (y : ι → ℝ) {s : Set ℝ} {M V : ℝ}
    (hI : ∀ i ∈ I, y i ≤ V) (hJ : ∀ j ∈ J, V < y j) (hs : ∀ u ∈ s, |u| ≤ M) :
    (sharpPairs I J y s 0 true).card ≤ (strip I y (V-M) V).card * (strip J y V (V+M)).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hmem,hΔ⟩ := Finset.mem_filter.mp hp
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hmem
  have hh := (abs_le.mp (hs _ hΔ.2)).2
  apply Finset.mem_product.mpr
  exact ⟨Finset.mem_filter.mpr ⟨hi,by constructor <;> linarith [hI _ hi,hJ _ hj]⟩,
    Finset.mem_filter.mpr ⟨hj,by constructor <;> linarith [hI _ hi,hJ _ hj]⟩⟩

theorem distant_partner {a b M V : ℝ} (ha : a ≤ V) (hb : V+M < b) : M < |b-a| :=
  lt_of_lt_of_le (by linarith) (le_abs_self _)

end Work2.Periodization
