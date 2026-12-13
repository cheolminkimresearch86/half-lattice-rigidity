module

public import Work2.W13SineTraceRelabel
public import Work2.W13SineDiagramIntegral

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! A single connected component of the actual, signed physical diagrams,
including all its occurrence identifications, equals its anchored frequency
block. This version is invariant under arbitrary finite relabeling. -/

noncomputable section
open MeasureTheory Finset Classical
open scoped FourierTransform
namespace Work2.Arithmetic
open Model
local instance instSetoidSingleTrace (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _
local instance instQuotientSingleTrace {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) :=
  Fintype.ofFinite _
variable {A : Type*} [Fintype A] {n : ℕ}

def sineSingleTotal (f : A → ℝ → ℂ) : ℂ :=
  ∑ u : SineSingle A, sineDiagramIntegral f (sineForget u)

private theorem sine_signed_by_decision {B : Type*} [Fintype B] [Nonempty B]
    [db : DecidableEq B] (b : Fin (n+1) → B) (F : SchwartzMap (Coordinates (n+1)) ℂ) :
    (∑ σ : {σ : Equiv.Perm B // σ.IsCycleOn Set.univ}, ((σ.val.sign:ℤ):ℂ) *
      ∫ y : B → ℝ, F (y ∘ b) * ∏ c, (sineKernel (y (σ.val c)-y c):ℂ)) =
      sinePhysicalAverage b F := by
  have hd : db = (fun i j => Classical.propDecidable (i = j)) := Subsingleton.elim _ _
  subst db
  exact sine_signed_physical_average b F

private theorem sine_single_diagonal (f : A → ℝ → ℂ) (e : Fin (n+1) ≃ A)
    (F : SchwartzMap (Coordinates (n+1)) ℂ)
    (he : ∀ x, F x = ∏ i, f (e i) (x i)) (s : Setoid A) :
    (∑ σ : {σ : Equiv.Perm (Quotient s) // σ.IsCycleOn Set.univ},
      sineDiagramIntegral f (sineForget ⟨s,σ⟩)) =
    sinePhysicalAverage (Quotient.mk s ∘ e) F := by
  have : Nonempty (Quotient s) := ⟨Quotient.mk s (e 0)⟩
  have hprod (y : Quotient s → ℝ) :
      F (y ∘ Quotient.mk s ∘ e) = ∏ i, f i (y (Quotient.mk s i)) := by
    rw [he]
    exact Equiv.prod_comp e (fun i => f i (y (Quotient.mk s i)))
  have h := sine_signed_by_decision (Quotient.mk s ∘ e) F
  simp_rw [hprod] at h
  exact h

theorem sine_single_physical (f : A → ℝ → ℂ) (e : Fin (n+1) ≃ A)
    (F : SchwartzMap (Coordinates (n+1)) ℂ) (hF : StrictTest F)
    (he : ∀ x, F x = ∏ i, f (e i) (x i)) :
    sineSingleTotal f = sinePhysicalConnected F := by
  unfold sineSingleTotal sinePhysicalConnected
  rw [Fintype.sum_sigma]
  apply Fintype.sum_equiv (sinePartitionPullback e)
  intro s
  let t := sinePartitionPullback e s
  let k : Quotient t ≃ Quotient s := Quotient.congr e (fun _ _ => Iff.rfl)
  have hk : k ∘ Quotient.mk t = Quotient.mk s ∘ e := rfl
  rw [sine_physical_average_relabel k (Quotient.mk t) Quotient.mk_surjective F hF, hk]
  exact sine_single_diagonal f e F he s

theorem sine_trace_tensor_exists (b : A → ℝ) (f : A → SchwartzMap ℝ ℂ)
    (ht : ∑ i, b i < 2)
    (hs : ∀ i, Function.support (𝓕 (f i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i))
    (e : Fin (n+1) ≃ A) :
    ∃ F : SchwartzMap (Coordinates (n+1)) ℂ, StrictTest F ∧ ∀ x, F x = ∏ i, f (e i) (x i) := by
  have hts (i) : tsupport (𝓕 (f i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i) :=
    closure_minimal (hs i) isClosed_Icc
  have hk (i) := isCompact_Icc.of_isClosed_subset isClosed_closure (hts (e i))
  obtain ⟨F, he, hK⟩ := exists_bandlimited_tensor (f ∘ e) hk
  refine ⟨F, ⟨(isCompact_univ_pi hk).of_isClosed_subset isClosed_closure hK, ?_⟩, he⟩
  intro w hw
  exact lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => abs_le.mpr (hts (e i) (hK hw i trivial))))
    ((Equiv.sum_comp e b).trans_lt ht)

theorem sine_single_anchored (b : A → ℝ) (f : A → SchwartzMap ℝ ℂ)
    (ht : ∑ i, b i < 2)
    (hs : ∀ i, Function.support (𝓕 (f i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i))
    (e : Fin (n+1) ≃ A) :
    sineSingleTotal (fun i => (f i : ℝ → ℂ)) =
      sineAnchored (fun i => 𝓕 (f (e i) : ℝ → ℂ)) := by
  obtain ⟨F, hF, he⟩ := sine_trace_tensor_exists b f ht hs e
  exact (sine_single_physical _ e F hF he).trans
    (sine_physical_tensor_anchored (f ∘ e) F hF he)

theorem sine_single_mean (b : A → ℝ) (f : A → SchwartzMap ℝ ℂ)
    (ht : ∑ i, b i < 2)
    (hs : ∀ i, Function.support (𝓕 (f i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i))
    (hc : Fintype.card A = 1) :
    sineSingleTotal (fun i => (f i : ℝ → ℂ)) = ∏ i, 𝓕 (f i : ℝ → ℂ) 0 := by
  let e : Fin 1 ≃ A := (Fintype.equivFinOfCardEq hc).symm
  obtain ⟨F, hF, he⟩ := sine_trace_tensor_exists b f ht hs e
  rw [sine_single_physical _ e F hF he, sine_physical_connected_one F hF]
  rw [show (F : Coordinates 1 → ℂ) = _ from funext he,
      fourier_coordinate_tensor (fun i => (f (e i) : ℝ → ℂ))]
  exact Equiv.prod_comp e (fun i => 𝓕 (f i : ℝ → ℂ) 0)

/-- Complete physical connected block formula for a nonempty label set. -/
theorem sine_single_total [Nonempty A] (b : A → ℝ) (f : A → SchwartzMap ℝ ℂ)
    (ht : ∑ i, b i < 2)
    (hs : ∀ i, Function.support (𝓕 (f i : ℝ → ℂ)) ⊆ Set.Icc (-b i) (b i)) :
    sineSingleTotal (fun i => (f i : ℝ → ℂ)) =
      if Fintype.card A = 1 then (∏ i, 𝓕 (f i : ℝ → ℂ) 0)
      else sineCenteredBlock (fun i => 𝓕 (f i : ℝ → ℂ)) := by
  by_cases hc : Fintype.card A = 1
  · rw [ite_eq_left hc]
    exact sine_single_mean b f ht hs hc
  rw [ite_eq_right hc]
  let G := fun i => 𝓕 (f i : ℝ → ℂ)
  suffices ∀ m (he : Fintype.card A = m), sineSingleTotal (fun i => (f i : ℝ → ℂ)) =
      sineCenteredOfCard G m he from this _ rfl
  rintro (_|_|m) he
  · exact (Fintype.card_ne_zero he).elim
  · exact (hc he).elim
  · exact sine_single_anchored b f ht hs (Fintype.equivFinOfCardEq he).symm

#print axioms sine_single_physical
#print axioms sine_trace_tensor_exists
#print axioms sine_single_anchored
#print axioms sine_single_mean
#print axioms sine_single_total
end Work2.Arithmetic
