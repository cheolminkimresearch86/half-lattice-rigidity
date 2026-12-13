module

public import Work2.W13SineTraceCycle
public import Work2.W13SineRotation

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Identification of the actual Fourier overlap with the two prefix maxima
in the symmetrized cumulant. Orders are lists of labels. Neither injectivity
nor distinct values of the frequencies assigned to those labels are required. -/
noncomputable section
open MeasureTheory Finset
namespace Work2.Arithmetic
open Model
variable {n : ℕ}

private theorem prefixPeak_take_le (v : List ℝ) (k : ℕ) : (v.take k).sum ≤ prefixPeak v := by
  induction v generalizing k with
  | nil => simp [prefixPeak]
  | cons a v ih =>
    cases k with
    | zero => simpa using prefixPeak_nonneg (a :: v)
    | succ k =>
      simp only [List.take_succ_cons, List.sum_cons, prefixPeak]
      exact (add_le_add_right (ih k) a).trans (le_max_right _ _)

private theorem prefixPeak_attained (v : List ℝ) :
    ∃ k, k ≤ v.length ∧ (v.take k).sum = prefixPeak v := by
  induction v with
  | nil => exact ⟨0, le_rfl, rfl⟩
  | cons a v ih =>
    obtain ⟨k, hk, h⟩ := ih
    rcases le_total 0 (a+prefixPeak v) with ha | ha
    · exact ⟨k+1, Nat.succ_le_succ hk, by simp [prefixPeak, h, max_eq_right ha]⟩
    · exact ⟨0, Nat.zero_le _, by simp [prefixPeak, max_eq_left ha]⟩

theorem sinePrefix_take (u : Coordinates n) (i : Fin (n+1)) :
    sinePrefix u i = ((List.ofFn u).take i.val).sum := by
  induction n with
  | zero => simp [sinePrefix]
  | succ n ih =>
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [List.ofFn_succ]
      simp only [Fin.val_succ, List.take_succ_cons, List.sum_cons,
        ← ih (fun j => u j.succ) i]
      unfold sinePrefix
      rw [Fin.sum_univ_succ]
      simp

private theorem sinePrefix_peak (u : Coordinates n) :
    univ.sup' univ_nonempty (sinePrefix u) = prefixPeak (List.ofFn u) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    rw [sinePrefix_take]
    exact prefixPeak_take_le _ _
  · obtain ⟨k, hk, h⟩ := prefixPeak_attained (List.ofFn u)
    rw [List.length_ofFn] at hk
    let i : Fin (n+1) := ⟨k, Nat.lt_succ_of_le hk⟩
    rw [← h, show k = i.val from rfl, ← sinePrefix_take]
    exact Finset.le_sup' _ (mem_univ _)

private theorem sinePrefix_trough (u : Coordinates n) :
    univ.inf' univ_nonempty (sinePrefix u) = -prefixPeak (List.ofFn (fun j => -u j)) := by
  have e (i : Fin (n+1)) : sinePrefix (fun j => -u j) i = -sinePrefix u i := by
    unfold sinePrefix
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by split <;> simp
  rw [← sinePrefix_peak]
  apply le_antisymm
  · rw [le_neg]
    apply Finset.sup'_le
    intro i _
    rw [e, neg_le_neg_iff]
    exact Finset.inf'_le _ (mem_univ _)
  · apply Finset.le_inf'
    intro i _
    rw [neg_le, ← e]
    exact Finset.le_sup' _ (mem_univ _)

theorem sinePrefixRange_peak (u : Coordinates n) :
    sinePrefixRange u = prefixPeak (List.ofFn u) + prefixPeak (List.ofFn (fun i => -u i)) := by
  rw [sinePrefixRange, sinePrefix_peak, sinePrefix_trough, sub_neg_eq_add]

/-- Include the closing frequency at the start. The endpoint is now zero
and gives the same two-sided range as the free walk translated by that step. -/
theorem sineClosed_peak (u : Coordinates n) :
    sinePrefixRange u = prefixPeak (List.ofFn (sineClosed u)) +
      prefixPeak (List.ofFn (fun i => -sineClosed u i)) := by
  have ha := sum_le_prefixPeak (List.ofFn u)
  have hb := sum_le_prefixPeak (List.ofFn (fun i => -u i))
  rw [List.sum_ofFn] at ha
  rw [List.sum_ofFn, Finset.sum_neg_distrib] at hb
  rw [sinePrefixRange_peak]
  conv_rhs => rw [List.ofFn_succ, List.ofFn_succ]
  simp only [sineClosed, Fin.cons_zero, Fin.cons_succ, neg_neg, prefixPeak]
  rw [max_eq_right (by linarith : 0 ≤ -(∑ i, u i) + prefixPeak (List.ofFn u)),
      max_eq_right (by linarith : 0 ≤ (∑ i, u i) + prefixPeak (List.ofFn (fun i => -u i)))]
  ring

theorem sineReorder_peak (e : Equiv.Perm (Fin (n+1))) (u : Coordinates n) :
    sinePrefixRange (sineReorder e u) =
      prefixPeak ((List.ofFn e).map (sineClosed u)) +
      prefixPeak ((List.ofFn e).map fun i => -sineClosed u i) := by
  rw [sineClosed_peak, sineClosed_reorder]
  simp only [List.map_ofFn, Function.comp_def]

/-- The strict-band formula for an arbitrary nonempty list of labels,
including those occurring as blocks of a partition. Prefixes end at the
current label. The last prefix has frequency zero. -/
theorem sine_order_overlap {A : Type*} (p : List A) (f : A → ℝ) (hp : p ≠ [])
    (hz : (p.map f).sum = 0) (hb : (p.map (fun i => |f i|)).sum < 2) :
    0 < 1 - (prefixPeak (p.map f) + prefixPeak (p.map fun i => -f i)) ∧
    (∫ z : ℝ, ∏ i : Fin p.length, sineBandIndicator (z + ((p.take (i.val+1)).map f).sum)) =
      ((1 - (prefixPeak (p.map f) + prefixPeak (p.map fun i => -f i)) : ℝ) : ℂ) := by
  cases p with
  | nil => contradiction
  | cons a t =>
    let u : Coordinates t.length := fun i => f (t.get i)
    have hu : List.ofFn u = t.map f := by
      change List.ofFn (f ∘ t.get) = _
      rw [← List.map_ofFn, List.ofFn_get]
    have hu₀ : -(∑ i, u i) = f a := by
      simp only [List.map_cons, List.sum_cons] at hz
      rw [← List.sum_ofFn, hu]
      linarith
    have hc : List.ofFn (sineClosed u) = (a :: t).map f := by
      rw [List.ofFn_succ]
      simp only [sineClosed, Fin.cons_zero, Fin.cons_succ, hu₀, hu, List.map_cons]
    have hn : List.ofFn (fun i => -sineClosed u i) = (a :: t).map (fun i => -f i) := by
      change List.ofFn (Neg.neg ∘ sineClosed u) = _
      rw [← List.map_ofFn, hc, List.map_map]
      rfl
    have hb' : ∑ i, |sineClosed u i| < 2 := by
      rw [← List.sum_ofFn]
      change (List.ofFn (abs ∘ sineClosed u)).sum < 2
      rw [← List.map_ofFn, hc, List.map_map]
      exact hb
    have h := sineAnchorOverlap_strict u hb'
    rw [sineClosed_peak, hc, hn] at h
    refine ⟨h.1, ?_⟩
    rw [← h.2]
    have he (i : Fin (t.length+1)) :
        (((a :: t).take (i.val+1)).map f).sum = f a + sinePrefix u i := by
      rw [List.take_succ_cons, List.map_cons, List.sum_cons, sinePrefix_take, hu, List.map_take]
    simp only [List.length_cons, he, ← add_assoc]
    exact integral_add_right_eq_self (fun z : ℝ => ∏ i, sineBandIndicator (z+sinePrefix u i)) (f a)

/-- Common-coordinate expression with the exact list statistic used in the
Hunt-Dyson symmetrization. Integrability is part of the conclusion. -/
theorem sine_cycle_peak_trace (σ e : Equiv.Perm (Fin (n+1)))
    (he : ∀ i, σ (e i) = e (finRotate (n+1) i))
    (F : Coordinates (n+1) → ℂ) (hF : Integrable F)
    (hb : ∀ w, Model.fourier F w ≠ 0 → ∑ i, |w i| < 2) :
    let g := fun u : Coordinates n =>
      ((1 - (prefixPeak ((List.ofFn e).map (sineClosed u)) +
        prefixPeak ((List.ofFn e).map fun i => -sineClosed u i)) : ℝ) : ℂ) *
      Model.fourier F (sineClosed u)
    Integrable g ∧ (∫ x : Coordinates (n+1), F x * ∏ i, (sineKernel (x (σ i)-x i):ℂ)) = ∫ u, g u := by
  have ht := sine_cycle_strict_trace σ e he F hF hb
  simp_rw [sineReorder_peak] at ht
  exact ht

#print axioms sineReorder_peak
#print axioms sine_order_overlap
#print axioms sine_cycle_peak_trace
end Work2.Arithmetic
