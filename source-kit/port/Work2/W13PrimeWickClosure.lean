module

public import Work2.W13PrimeWickLimits

@[expose] public section

/-! Reindex the true prime rows in each partition fiber. Every nonempty
non-pair fiber either has one label and vanishes identically, or has at
least three labels and its mass tends to zero. -/
noncomputable section
open Finset Classical Filter
open scoped Topology
namespace Work2.Arithmetic

private theorem fiber_positive {A : Type*} [Fintype A] (s : Setoid A) (c : Quotient s) :
    0 < Fintype.card (LabelBlock s c) := by
  obtain ⟨i,hi⟩ := Quotient.exists_rep c
  exact Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩

private theorem nonpair_fiber {n : ℕ} (b C : Fin n→ℝ) (G : Fin n→ℝ→ℂ) (hG : ∀i x,‖G i x‖≤C i)
    (s : Setoid (Fin n)) (c : Quotient s) (hc : Fintype.card (LabelBlock s c)≠2) :
    Tendsto (fun t : ℝ => ∑ p,‖blockRow t b G s c p‖) atTop (𝓝 0) := by
  let A := LabelBlock s c
  let N (t : ℝ) := maxMode t b+1
  have hpos := fiber_positive s c
  by_cases h1 : Fintype.card A=1
  · let e := (Fintype.equivFinOfCardEq h1).symm
    have hzero (t : ℝ) (p : Fin (N t)) : blockRow t b G s c p=0 := by
      unfold blockRow
      rw [←localPrimeRow_reindex e]
      exact actual_singleton_zero .. 
    simp only [hzero,norm_zero,sum_const_zero]
    exact tendsto_const_nhds
  · let e := (Fintype.equivFin A).symm
    have hr : 3≤Fintype.card A := by
      have h₀ : 0<Fintype.card A := hpos
      have hn : Fintype.card A≠2 := hc
      omega
    have H := large_named_mass_limit hr (fun i => b (e i).val) (fun i => G (e i).val)
      (fun i => C (e i).val) (fun i => hG (e i).val) N
    have re (t : ℝ) (p : ℕ) := localPrimeRow_reindex e t (fun i : A => b i.val) (fun i : A => G i.val) p
    simpa only [blockRow,N,re] using H

private theorem bounded_fiber {n : ℕ} (b C : Fin n→ℝ) (G : Fin n→ℝ→ℂ) (hb : ∀i,0≤b i)
    (hG : ∀i x,‖G i x‖≤C i) (s : Setoid (Fin n)) (c : Quotient s) :
    ∃ K : ℝ, ∀ᶠ t in atTop, (∑ p,‖blockRow t b G s c p‖)≤K := by
  by_cases h2 : Fintype.card (LabelBlock s c)=2
  · let e := (Fintype.equivFinOfCardEq h2).symm
    refine ⟨pairConstant (fun i => b (e i).val) (fun i => C (e i).val),?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with t ht hl
    have H := pair_named_mass ht hl (fun i => b (e i).val) (fun i => C (e i).val)
      (hb (e 0).val) (fun i => G (e i).val) (fun i => hG (e i).val) (maxMode t b+1)
    have re (p : ℕ) := localPrimeRow_reindex e t (fun i => b i.val) (fun i => G i.val) p
    simpa only [blockRow,re] using H
  · exact ⟨1,((nonpair_fiber b C G hG s c h2).eventually_lt_const zero_lt_one).mono fun _ h => h.le⟩

private theorem collision_fibers {n : ℕ} (b C : Fin n→ℝ) (G : Fin n→ℝ→ℂ) (hG : ∀i x,‖G i x‖≤C i)
    (s : Setoid (Fin n)) (hs : IsPairPartition s) (i j : Quotient s) :
    Tendsto (fun t : ℝ => ∑ p,‖blockRow t b G s i p‖*‖blockRow t b G s j p‖) atTop (𝓝 0) := by
  let e := (Fintype.equivFinOfCardEq (hs i)).symm
  let f := (Fintype.equivFinOfCardEq (hs j)).symm
  have H := pair_named_collision_limit (fun k => b (e k).val) (fun k => b (f k).val)
    (fun k => G (e k).val) (fun k => G (f k).val) (fun k => C (e k).val) (fun k => C (f k).val)
    (fun k => hG (e k).val) (fun k => hG (f k).val) (fun t => maxMode t b+1)
  have re (t : ℝ) (p : ℕ) := localPrimeRow_reindex e t (fun k => b k.val) (fun k => G k.val) p
  have rf (t : ℝ) (p : ℕ) := localPrimeRow_reindex f t (fun k => b k.val) (fun k => G k.val) p
  simpa only [blockRow,re,rf] using H

/-- For the original finite prime polynomial at every order, only the
independent products associated with perfect matchings survive. -/
theorem arbitrary_prime_diagonal_wick {n : ℕ} (b C : Fin n→ℝ) (G : Fin n→ℝ→ℂ) (hb : ∀i,0≤b i)
    (hG : ∀i x,‖G i x‖≤C i) :
    Tendsto (fun t => primeDiagonal t b G - finitePrimeWick t b G) atTop (𝓝 0) := by
  apply diagonal_wick_of_row_estimates b G (bounded_fiber b C G hb hG)
  · intro s hs
    obtain ⟨c,hc⟩ := not_forall.mp hs
    exact ⟨c,nonpair_fiber b C G hG s c hc⟩
  · intro s hs i j _
    exact collision_fibers b C G hG s hs i j

#print axioms arbitrary_prime_diagonal_wick
end Work2.Arithmetic
