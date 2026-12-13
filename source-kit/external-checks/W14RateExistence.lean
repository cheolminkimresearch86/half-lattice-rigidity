module

public import W14SingleRate

@[expose] public section
/-! The classical selection here is deliberately isolated from the algorithm.
In particular there is no computable definition of the tensor modulus here. -/
open Filter MeasureTheory
open scoped Topology
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.Model Work2.Quantitative

private theorem per_tensor_bound_exists (rh : RiemannHypothesis) {n : ℕ} (hn : 0<n)
    (q : Fin n → ℚ) (D m : ℕ) :
    ∃ N : ℕ, 0<D → 0<m → (∑ i, (|q i|+1/(D:ℚ)))<2 →
      ∀ G : SchwartzMap (Coordinates n) ℂ, StrictTest G →
      (∀ x, G x=∏ i,modulation (q i) (x i)*(Cutoffs.chi ((1/(D:ℝ))*x i):ℂ)) →
      ∀ T : ℝ, (N:ℝ) ≤ T →
        ‖physicalTest (actual_normalizedCounting rh) G T - sineTest G‖ ≤ 1/(m:ℝ) := by
  classical
  by_cases h : 0<D ∧ 0<m ∧ (∑ i, (|q i|+1/(D:ℚ)))<2 ∧
      ∃ G : SchwartzMap (Coordinates n) ℂ, StrictTest G ∧
      (∀ x, G x=∏ i,modulation (q i) (x i)*(Cutoffs.chi ((1/(D:ℝ))*x i):ℂ))
  · obtain ⟨hd,hm,hw,G,hG,hg⟩ := h
    have hp : TensorProbe G := by
      refine ⟨hG,fun i => (q i:ℝ),1/(D:ℝ),by positivity,?_,hg⟩
      have hw' := (Rat.cast_lt (K:=ℝ)).mpr hw
      push_cast at hw'
      exact hw'
    have ht := physical_tensor_limit _ (Weil.Native.actualTranslatedExplicitFormula rh)
      (fun _ hk => actual_uniformPhysicalMoment rh hk) hn G hp
    obtain ⟨a,ha⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 ht (1/(m:ℝ)) (by positivity))
    obtain ⟨N,hN⟩ := exists_nat_gt a
    refine ⟨N,?_⟩
    intro _ _ _ F _ hf T hT
    have he : F=G := by ext x; exact (hf x).trans (hg x).symm
    rw [he]
    simpa [dist_eq_norm] using (ha T (hN.le.trans hT)).le
  · exact ⟨0,fun hd hm hw G hG hg => (h ⟨hd,hm,hw,G,hG,hg⟩).elim⟩

theorem tensor_modulus_exists (rh : RiemannHypothesis) :
    ∃ N : (n : ℕ) → (Fin n → ℚ) → ℕ → ℕ → ℕ, ∀ n, 0<n → TensorModulusSpec rh n (N n) := by
  have aux (n : ℕ) : ∃ N, 0<n → TensorModulusSpec rh n N := by
    by_cases hn : 0<n
    · choose N hN using per_tensor_bound_exists rh hn
      exact ⟨N,fun _ => hN⟩
    · exact ⟨fun _ _ _ => 0,fun h => (hn h).elim⟩
  choose N hN using aux
  exact ⟨N,hN⟩

/-- One natural threshold valid simultaneously for every admissible d. -/
theorem uniform_rational_threshold_exists (rh : RiemannHypothesis)
    (ε : ℚ) (he : 0<ε) :
    ∃ H : ℕ, ∀ d : ℝ, 0<d → d<1/2 → ∀ V : ℝ, (H:ℝ)≤V →
      let h := actual_normalizedCounting rh
      let M := corollaryM ε
      let δ := radius M d
      (ε:ℝ)≤fullShortDensity h d V →
        M⁻¹^2≤fullDefectDensity h M δ V ∧ M⁻¹^2≤fullDefectDensity h (2*M) (δ/2) V := by
  obtain ⟨N,hN⟩ := tensor_modulus_exists rh
  exact ⟨singleRateFloor ε N,fun d hd hd' _ hV =>
    rational_corollary_from_single_rate rh d hd hd' ε he N (fun n hn _ => hN n (by omega)) hV⟩

#print axioms tensor_modulus_exists
#print axioms uniform_rational_threshold_exists
end Work2.Arithmetic.CountBridge
