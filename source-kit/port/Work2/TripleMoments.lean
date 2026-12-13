module

public import Work2.OccupationLaw

@[expose] public section

/-! Uniform third-moment control of the sample counts in every anchored
triple, including both repeated and distinct sites. -/
noncomputable section
open MeasureTheory
namespace Work2

theorem anchoredTripleCount_bound (N : ℤ → ℕ) (j k : ℤ) :
    anchoredTripleCount N j k ≤ (N 0)^3 + (N j)^3 + (N k)^3 := by
  let M := max (N 0) (max (N j) (N k))
  have h₀ : N 0 ≤ M := le_max_left _ _
  have hj : N j ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hk : N k ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have h₂ (n : ℕ) (h : n ≤ M) : falling2 n ≤ M*M :=
    Nat.mul_le_mul h ((Nat.sub_le ..).trans h)
  have h₃ : falling3 (N 0) ≤ M^3 := by
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul (h₂ _ h₀) ((Nat.sub_le ..).trans h₀)
  have hcube : M^3 ≤ (N 0)^3 + (N j)^3 + (N k)^3 := by
    dsimp [M]
    rcases le_total (N j) (N k) with h|h
    · rw [max_eq_right h]
      rcases le_total (N 0) (N k) with u|u <;> simp [max_eq_right, max_eq_left, u] <;> omega
    · rw [max_eq_left h]
      rcases le_total (N 0) (N j) with u|u <;> simp [max_eq_right, max_eq_left, u] <;> omega
  apply le_trans _ hcube
  unfold anchoredTripleCount
  split_ifs
  · exact h₃
  · simpa [pow_succ] using Nat.mul_le_mul (h₂ _ h₀) hk
  · simpa [pow_succ] using Nat.mul_le_mul (h₂ _ h₀) hj
  · simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul (h₂ _ hj) h₀
  · simpa [pow_succ] using Nat.mul_le_mul (Nat.mul_le_mul h₀ hj) hk

theorem measurable_anchoredTripleCount (j k : ℤ) :
    Measurable (fun N : ℤ → ℕ => (anchoredTripleCount N j k : ℝ)) := by
  apply (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
  have h (i : ℤ) : Measurable (fun N : ℤ → ℕ => N i) := measurable_pi_apply i
  have h₂ (i : ℤ) : Measurable (fun N : ℤ → ℕ => falling2 (N i)) :=
    (measurable_of_countable falling2).comp (h i)
  have h₃ : Measurable (fun N : ℤ → ℕ => falling3 (N 0)) :=
    (measurable_of_countable falling3).comp (h 0)
  unfold anchoredTripleCount
  split_ifs
  · exact h₃
  · exact (h₂ 0).mul (h k)
  · exact (h₂ 0).mul (h j)
  · exact (h 0).mul (h₂ j)
  · exact ((h 0).mul (h j)).mul (h k)

theorem integrable_anchoredTripleCount (Q : Measure (ℤ → ℕ)) (h₃ : ∀ k : ℤ,
    Integrable (fun N : ℤ → ℕ => (N k : ℝ)^3) Q) (j k : ℤ) :
    Integrable (fun N => (anchoredTripleCount N j k : ℝ)) Q := by
  apply (((h₃ 0).add (h₃ j)).add (h₃ k)).mono' (measurable_anchoredTripleCount _ _).aestronglyMeasurable
  apply ae_of_all
  intro N
  simp only [Real.norm_natCast, Pi.add_apply]
  exact_mod_cast anchoredTripleCount_bound N j k

theorem anchoredTriple_mean_bound (Q : Measure (ℤ → ℕ))
    (hs : ∀ i : ℤ, MeasurePreserving (Windows.siteShift i) Q Q)
    (h₃ : ∀ k : ℤ, Integrable (fun N : ℤ → ℕ => (N k : ℝ)^3) Q) (j k : ℤ) :
    |∫ N, (anchoredTripleCount N j k : ℝ) ∂Q| ≤ 3 * ∫ N, (N 0 : ℝ)^3 ∂Q := by
  have he (i : ℤ) : (∫ N, (N i : ℝ)^3 ∂Q) = ∫ N, (N 0 : ℝ)^3 ∂Q := by
    have hm : Measurable (fun N : ℤ → ℕ => (N 0 : ℝ)^3) :=
      ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (measurable_pi_apply 0)).pow_const _
    have h := integral_map (hs i).measurable.aemeasurable hm.aestronglyMeasurable (μ := Q)
    rw [(hs i).map_eq] at h
    simpa [Windows.siteShift] using h.symm
  rw [abs_of_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _)]
  calc
    _ ≤ ∫ N, (N 0 : ℝ)^3 + (N j : ℝ)^3 + (N k : ℝ)^3 ∂Q := by
      apply integral_mono (integrable_anchoredTripleCount Q h₃ _ _) (((h₃ 0).add (h₃ j)).add (h₃ k))
      intro N
      change (anchoredTripleCount N j k : ℝ) ≤ (N 0 : ℝ)^3 + (N j : ℝ)^3 + (N k : ℝ)^3
      exact_mod_cast anchoredTripleCount_bound N j k
    _ = _ := by
      have hi : Integrable (fun N : ℤ → ℕ => (N 0 : ℝ)^3 + (N j : ℝ)^3) Q := (h₃ 0).add (h₃ j)
      rw [integral_add hi (h₃ k), integral_add (h₃ 0) (h₃ j), he j, he k]
      ring

#print axioms anchoredTripleCount_bound
#print axioms measurable_anchoredTripleCount
#print axioms integrable_anchoredTripleCount
#print axioms anchoredTriple_mean_bound
end Work2
