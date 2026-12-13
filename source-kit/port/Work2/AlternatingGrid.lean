module

public import Work2.AlternatingPlane

@[expose] public section

/-! A free alternating coordinate cancels inside the anchored sum over all
relative integer gaps. The remaining bounded kernels can depend on all
other coordinates. -/
noncomputable section
open MeasureTheory Set Filter
namespace Work2.Suspension
open Model

abbrev filled {n : ℕ} (j : Fin (n+1)) (q : Fin n → ℤ) : Fin (n+1) → ℤ := j.insertNth 0 q

def gapSample {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (s : Fin n → ℤ) : ℂ :=
  ∫ a : ℝ, F (fun k => a+(s k : ℝ)/2)

set_option maxHeartbeats 1000000 in
theorem anchored_alternating_zero {n : ℕ} (F : SchwartzMap (Coordinates (n+2)) ℂ)
    (hF : StrictTest F) (j i : Fin (n+2)) (hji : j ≠ i) (B : (Fin (n+2) → ℤ) → ℂ)
    (hB : ∀ s t, (∀ k, k ≠ i → s k = t k) → B s = B t)
    (hsum : Summable (fun q : Fin (n+1) → ℤ =>
      ((-1:ℂ)^((filled j q) i) * B (filled j q)) * gapSample F (filled j q))) :
    (∑' q : Fin (n+1) → ℤ,
      ((-1:ℂ)^((filled j q) i) * B (filled j q)) * gapSample F (filled j q)) = 0 := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hji.symm
  let I := j.succAbove k
  let S (m : ℤ) (r : Fin n → ℤ) : Fin (n+2) → ℤ := j.insertNth 0 (k.insertNth m r)
  have h0 (m : ℤ) (r : Fin n → ℤ) : S m r I = m := by simp [S,I]
  have hfixed (m : ℤ) (r : Fin n → ℤ) (t : Fin (n+2)) (ht : t ≠ I) : S m r t = S 0 r t := by
    by_cases hj : t=j
    · simp [hj,S]
    obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq hj
    have hv : v ≠ k := fun he => ht (congrArg _ he)
    obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hv
    simp [S]
  have hgap (m : ℤ) (r : Fin n → ℤ) :
      gapSample F (S m r) = ∫ a : ℝ, F (fun t => (a + if t=I then (m:ℝ)/2 else 0) + (S 0 r t:ℝ)/2) := by
    apply integral_congr_ae
    filter_upwards with a
    congr 1
    funext t
    by_cases h : t=I
    · simp [h,h0]
    · simp [h,hfixed m r t h]
  let g (q : Fin (n+1) → ℤ) := (((-1:ℂ)^((filled j q) I) * B (filled j q)) *
    gapSample F (filled j q))
  let e := (Equiv.prodComm (Fin n → ℤ) ℤ).trans (Fin.insertNthEquiv (fun _ : Fin (n+1) => ℤ) k)
  change ∑' q, g q = 0
  have hs' : Summable (fun c => g (e c)) := e.summable_iff.mpr hsum
  rw [← e.tsum_eq g, hs'.tsum_prod]
  trans ∑' _ : Fin n → ℤ, (0:ℂ)
  swap
  · simp
  apply tsum_congr
  intro r
  change (∑' m : ℤ, ((-1:ℂ)^(S m r I) * B (S m r)) * gapSample F (S m r)) = 0
  have eq (m : ℤ) : ((-1:ℂ)^(S m r I) * B (S m r)) * gapSample F (S m r) =
      B (S 0 r) * ((∫ a : ℝ, F (fun t => (a + if t=I then (m:ℝ)/2 else 0) + (S 0 r t:ℝ)/2)) * (-1:ℂ)^m) := by
    rw [h0, hB _ _ (hfixed m r), hgap]
    ring
  simp_rw [eq]
  rw [tsum_mul_left]
  rw [alternating_averaged_gap_zero I j hji F hF (fun t => (S 0 r t:ℝ)/2), mul_zero]

#print axioms anchored_alternating_zero
end Work2.Suspension
