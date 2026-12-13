module

public import Work2.Model
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

@[expose] public section

/-! A compact support in the paper's open region leaves a uniform margin.
The first coordinate of the frequency slice absorbs the anchor frequency. -/
open Set
open scoped BigOperators
namespace Work2.Model
noncomputable def bandwidth {n : ℕ} (ξ : Coordinates n) := ∑ i, |ξ i|
noncomputable def anchorFrequency {n : ℕ} (u : ℝ) (ξ : Coordinates n) : Coordinates (n+1) :=
  Fin.cons (u - ∑ i, ξ i) ξ

theorem continuous_bandwidth (n : ℕ) : Continuous (@bandwidth n) := by unfold bandwidth; fun_prop

theorem continuous_anchorFrequency (n : ℕ) (u : ℝ) :
    Continuous (anchorFrequency (n := n) u) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [anchorFrequency, Fin.cons_zero]
    fun_prop
  · simpa [anchorFrequency] using continuous_apply j

theorem strictTest_iff_margin {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) :
    StrictTest F ↔ IsCompact (tsupport (fourier F)) ∧
      ∃ b : ℝ, b < 2 ∧ ∀ ξ ∈ tsupport (fourier F), bandwidth ξ ≤ b := by
  constructor
  · rintro ⟨hc,hs⟩
    refine ⟨hc, ?_⟩
    rcases (tsupport (fourier F)).eq_empty_or_nonempty with he|hne
    · exact ⟨0, by norm_num, by simp [he]⟩
    obtain ⟨ξ,hξ,hmax⟩ := hc.exists_isMaxOn hne (continuous_bandwidth n).continuousOn
    exact ⟨bandwidth ξ, hs hξ, fun η hη => hmax hη⟩
  · rintro ⟨hc,b,hb,hm⟩
    exact ⟨hc,fun ξ hξ => lt_of_le_of_lt (hm ξ hξ) hb⟩

theorem bandwidth_anchor_le {n : ℕ} (u : ℝ) (ξ : Coordinates n) :
    bandwidth (anchorFrequency u ξ) ≤ |u| + bandwidth (anchorFrequency 0 ξ) := by
  simp only [bandwidth, Fin.sum_univ_succ, anchorFrequency, Fin.cons_zero, Fin.cons_succ,
    zero_sub, abs_neg]
  linarith [abs_sub (u:ℝ) (∑ i, ξ i)]

/-- Uniform choice of a narrow anchor for an arbitrary compact relative spectrum. -/
theorem exists_anchor_margin {n : ℕ} {K : Set (Coordinates n)} (hc : IsCompact K)
    (hs : ∀ ξ ∈ K, bandwidth (anchorFrequency 0 ξ) < 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ξ ∈ K, ∀ u : ℝ, |u| ≤ ε →
      bandwidth (anchorFrequency u ξ) < 2 := by
  rcases K.eq_empty_or_nonempty with he|hne
  · exact ⟨1,by norm_num,by simp [he]⟩
  have cont := (continuous_bandwidth (n+1)).comp (continuous_anchorFrequency n 0)
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn hne cont.continuousOn
  let b := bandwidth (anchorFrequency 0 x)
  have hb : b < 2 := hs x hx
  refine ⟨(2-b)/2, by linarith, fun ξ hξ u hu => ?_⟩
  have hm : bandwidth (anchorFrequency 0 ξ) ≤ b := hmax hξ
  linarith [bandwidth_anchor_le u ξ]
end Work2.Model
