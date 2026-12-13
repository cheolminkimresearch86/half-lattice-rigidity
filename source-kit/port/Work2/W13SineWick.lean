module
public import Work2.W13SineConnectedIntegral
public import Work2.W13PrimeSchwartz
@[expose] public section
/-! Integrate the connected multiplier on each independent zero-sum hyperplane,
then assemble the centered partition sum. Identifying this sum with the full
physical determinant moment is a separate change-of-variables problem. -/
noncomputable section
open Finset MeasureTheory Classical
open scoped FourierTransform Topology ContDiff
namespace Work2.Arithmetic
local instance instSetoidSineWick (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _
local instance instQuotientSineWick {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _
variable {A : Type*} [Fintype A]

/-- The product support must constrain all independently chosen frequencies. -/
def sineStrict (G : A → ℝ → ℂ) : Prop :=
  ∀ x : A → ℝ, (∀ i, G i (x i) ≠ 0) → ∑ i, |x i| < 2

theorem sineStrict.relabel {G : A → ℝ → ℂ} (h : sineStrict G) {B : Type*} [Fintype B]
    (e : B ≃ A) : sineStrict (G ∘ e) := by
  intro x hx
  have H := h (x ∘ e.symm) (fun i => by simpa using hx (e.symm i))
  rw [←e.sum_comp] at H
  simpa using H

theorem sineStrict_of_widths (b : A → ℝ) (G : A → ℝ → ℂ) (ht : ∑ i,b i < 2)
    (hs : ∀ i, Function.support (G i) ⊆ Set.Icc (-b i) (b i)) : sineStrict G := by
  intro x hx
  exact lt_of_le_of_lt (sum_le_sum (fun i _ => abs_le.mpr (hs i (hx i)))) ht

def sineAnchored {n : ℕ} (G : Fin (n+1) → ℝ → ℂ) : ℂ :=
  ∫ u : Fin n → ℝ, sineConnectedIntegral (sineClosed u) * ∏ i, G i (sineClosed u i)

theorem sine_anchored_higher {n : ℕ} (G : Fin (n+1) → ℝ → ℂ)
    (hn : 2 ≤ n) (h : sineStrict G) : sineAnchored G = 0 := by
  unfold sineAnchored
  refine Eq.trans (integral_congr_ae (g:=fun _ => (0:ℂ)) ?_) (integral_zero _ _)
  filter_upwards with u
  by_cases hx : ∀ i, G i (sineClosed u i) ≠ 0
  · rw [sine_connected_integral_higher _ (by simp; omega) (sineClosed_sum u) (h _ hx),zero_mul]
  · push Not at hx
    obtain ⟨i,hi⟩ := hx
    rw [prod_eq_zero (mem_univ i) hi,mul_zero]

theorem sine_anchored_pair (G : Fin 2 → ℝ → ℂ) (h : sineStrict G) :
    sineAnchored G = mixedPairCovariance (G 0) (G 1) := by
  rw [mixedPairCovariance_symm,sineAnchored,mixedPairCovariance,
    ←(volume_preserving_funUnique (Fin 1) ℝ).integral_comp']
  apply integral_congr_ae
  filter_upwards with u
  change _ = (↑|u 0|:ℂ) * (G 1 (u 0) * G 0 (-(u 0)))
  have h0 : sineClosed u 0 = -u 0 := by simp [sineClosed]
  have h1 : sineClosed u 1 = u 0 := by rfl
  by_cases hx : ∀ i, G i (sineClosed u i) ≠ 0
  · rw [sine_connected_integral_pair _ (by simp) (sineClosed_sum u) (h _ hx)]
    rw [Fin.sum_univ_two,Fin.prod_univ_two,h0,h1,abs_neg]
    push_cast
    ring
  · rw [Fin.prod_univ_two,h0,h1]
    rw [Fin.forall_fin_two,h0,h1] at hx
    simp only [ne_eq,not_and_or,not_not] at hx
    rcases hx with hx|hx <;> simp [hx]

/-- Centering deletes singleton blocks. Higher blocks use the same anchored
integral as pairs, with the dimension determined by the actual fiber size. -/
def sineCenteredOfCard (G : A → ℝ → ℂ) : (m : ℕ) → Fintype.card A=m → ℂ
  | 0, _ => 0
  | 1, _ => 0
  | _+2, h => sineAnchored (G ∘ (Fintype.equivFinOfCardEq h).symm)

def sineCenteredBlock (G : A → ℝ → ℂ) := sineCenteredOfCard G (Fintype.card A) rfl

theorem sine_centered_not_pair (G : A → ℝ → ℂ) (h : sineStrict G)
    (hn : Fintype.card A ≠ 2) : sineCenteredBlock G = 0 := by
  suffices ∀ m (he : Fintype.card A=m), sineCenteredOfCard G m he=0 by exact this _ rfl
  rintro (_|_|_|k) he
  · rfl
  · rfl
  · contradiction
  · exact sine_anchored_higher _ (by omega) (h.relabel (Fintype.equivFinOfCardEq he).symm)

theorem sine_centered_pair (G : A → ℝ → ℂ) (h : sineStrict G) (hc : Fintype.card A = 2) :
    sineCenteredBlock G =
    let e := (Fintype.equivFinOfCardEq hc).symm
    mixedPairCovariance (G (e 0)) (G (e 1)) := by
  have H (m : ℕ) (he : Fintype.card A=m) : sineCenteredBlock G = sineCenteredOfCard G m he := by
    subst m
    rfl
  rw [H _ hc]
  exact sine_anchored_pair _ (h.relabel (Fintype.equivFinOfCardEq hc).symm)

#print axioms sine_anchored_pair
#print axioms sine_centered_not_pair
end Work2.Arithmetic
