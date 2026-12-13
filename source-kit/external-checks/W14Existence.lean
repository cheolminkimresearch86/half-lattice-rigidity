module

public import W14DyadicRows

@[expose] public section

/-! This proof uses choice. It provides no execution of the required modulus. -/
open Filter MeasureTheory
open scoped Topology
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W8 Work2.Model Work2.Quantitative

private theorem exists_dyadic_bound (rh : RiemannHypothesis) {n : ℕ} (hn : 2≤n)
    (F : SchwartzMap (Coordinates n) ℂ) (hf : StrictTest F) (e : ℝ) (he : 0<e) :
    ∃ N : ℕ, ∀ T : ℝ, (N:ℝ)≤T →
      ‖dyadicAverage (signedTuple (actual_normalizedCounting rh) F) T - sineTest F‖ ≤ e := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (dyadic_strict_limit rh hn F hf) e he)
  obtain ⟨N,hN⟩ := exists_nat_gt a
  exact ⟨N,fun T ht => by simpa [dist_eq_norm] using (ha T (hN.le.trans ht)).le⟩

theorem dyadic_rows_exist (rh : RiemannHypothesis) (ε : ℚ) (he : 0 < ε) :
    ∃ N L, DyadicRows rh ε he N L := by
  unfold DyadicRows
  by_cases hu : ε ≤ 25
  · simp only [dite_eq_left hu]
    have h (i : CertificateTag) : ∃ N : ℕ, 2 ≤ i.order → ∀ T : ℝ, (N:ℝ)≤T →
        let F := (rationalProbe (smallQ_pos he) (smallQ_le hu) i).test
        ‖dyadicAverage (signedTuple (actual_normalizedCounting rh) F) T - sineTest F‖ ≤
          (accuracyQ (ε/400):ℝ)/4 := by
      by_cases hi : 2 ≤ i.order
      · have ep : 0 < accuracyQ (ε/400) := by unfold accuracyQ; positivity
        obtain ⟨N,hN⟩ := exists_dyadic_bound rh hi _
          (rationalProbe (smallQ_pos he) (smallQ_le hu) i).strict
          ((accuracyQ (ε/400):ℝ)/4) (by positivity)
        exact ⟨N, fun _ => hN⟩
      · exact ⟨0, fun hi' => (hi hi').elim⟩
    choose N hN using h
    exact ⟨N,0,hN⟩
  · simp only [dite_eq_right hu]
    obtain ⟨L,hL⟩ := exists_dyadic_bound rh (by decide) _ largePaperTest_strict (1/4) (by norm_num)
    exact ⟨fun _ => 0,L,hL⟩

#print axioms dyadic_rows_exist
end Work2.Arithmetic.CountBridge
