module

public import Work2.CardinalDecay
public import Work2.TripleLimit

@[expose] public section

/-! Removing the dilation and spatial cutoff in the adjacent cardinal tests.
Finite-frequency identities for the smooth tests remain an explicit input. -/

open Filter MeasureTheory
open scoped Topology
namespace Work2

noncomputable def cutoffCardinal (j : ℤ) (r ε : ℝ) (χ : ℝ → ℝ) (x : ℝ) : ℝ :=
  adjacentCardinal j (r*x) * χ (ε*x)

private theorem cardinalCutoff_tendsto (j : ℤ) (x : ℝ) {r ε : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1))
    (he : Tendsto ε atTop (𝓝 0)) {χ : ℝ → ℝ} (hc : Continuous χ) (hχ : χ 0 = 1) :
    Tendsto (fun n => cutoffCardinal j (r n) (ε n) χ x) atTop (𝓝 (adjacentCardinal j x)) := by
  have hh : Continuous fun p : ℝ × ℝ => cutoffCardinal j p.1 p.2 χ x := by
    unfold cutoffCardinal adjacentCardinal
    fun_prop
  simpa [Function.comp_def, cutoffCardinal, hχ] using (hh.tendsto ((1,0):ℝ × ℝ)).comp (hr.prodMk_nhds he)

theorem summable_cardinalMajorant : Summable (fun i : ℤ => 1 / (1+|(i:ℝ)/2|)^2) := by
  have hinj : Function.Injective (fun i : ℤ => (i,(0:ℤ))) := fun _ _ h => congrArg Prod.fst h
  have H := summable_tripleEnvelope.comp_injective hinj
  simpa [Function.comp_def, tripleEnvelope, sq, div_mul_div_comm] using H

theorem tendsto_cutoffCardinal_lattice (j : ℤ) (a : ℤ → ℝ) {r ε : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 1)) (hr' : ∀ n, 1/2 ≤ r n) (he : Tendsto ε atTop (𝓝 0))
    {χ : ℝ → ℝ} (hc : Continuous χ) (hχ : χ 0 = 1) {B C : ℝ}
    (hB : ∀ x, |χ x| ≤ B) (hC : ∀ i, |a i| ≤ C) :
    Tendsto (fun n => ∑' i : ℤ, a i * cutoffCardinal j (r n) (ε n) χ ((i:ℝ)/2))
      atTop (𝓝 (a j + a (j+1))) := by
  rw [← adjacentCardinal_tsum a j]
  let K : ℝ := 2*(5+2*|(j:ℝ)|)^2+16
  apply tendsto_tsum_of_dominated_convergence (summable_cardinalMajorant.mul_left (C*B*K))
  · intro i
    exact (cardinalCutoff_tendsto j _ hr he hc hχ).const_mul _
  · apply Eventually.of_forall
    intro n i
    let x : ℝ := (i:ℝ)/2
    have hx : 0 < (1+|x|)^2 := by positivity
    have hK : |adjacentCardinal j (r n*x)| ≤ K/(1+|x|)^2 :=
      (le_div_iff₀ hx).2 (adjacentCardinal_dilated_bound j x (r n) (hr' n))
    rw [Real.norm_eq_abs, cutoffCardinal, abs_mul, abs_mul]
    change |a i| * (|adjacentCardinal j (r n*x)| * |χ (ε n*x)|) ≤ C*B*K*(1/(1+|x|)^2)
    have hnon : 0 ≤ C := (abs_nonneg _).trans (hC i)
    calc
      _ ≤ C*((K/(1+|x|)^2)*B) := by gcongr <;> first | apply hC | apply hB
      _ = _ := by ring

/-- Whichever reference law is used, equality of the regularized tests implies
that the two raw mass sequences differ only by an alternating multiple. -/
theorem pair_recursion_of_cutoffs (a b : ℤ → ℝ) {r ε : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 1)) (hr' : ∀ n, 1/2 ≤ r n) (he : Tendsto ε atTop (𝓝 0))
    {χ : ℝ → ℝ} (hc : Continuous χ) (hχ : χ 0 = 1) {B C D : ℝ}
    (hB : ∀ x, |χ x| ≤ B) (hC : ∀ i, |a i| ≤ C) (hD : ∀ i, |b i| ≤ D)
    (hmatch : ∀ j n, (∑' i : ℤ, a i * cutoffCardinal j (r n) (ε n) χ ((i:ℝ)/2)) =
      ∑' i : ℤ, b i * cutoffCardinal j (r n) (ε n) χ ((i:ℝ)/2)) (j : ℤ) :
    a j - b j = (-1 : ℝ)^j * (a 0 - b 0) := by
  apply adjacentCardinal_rigidity a b _ j
  intro l
  simp_rw [adjacentCardinal_tsum]
  have ha := tendsto_cutoffCardinal_lattice l a hr hr' he hc hχ hB hC
  simp_rw [hmatch] at ha
  exact tendsto_nhds_unique ha (tendsto_cutoffCardinal_lattice l b hr hr' he hc hχ hB hD)

#print axioms tendsto_cutoffCardinal_lattice
#print axioms pair_recursion_of_cutoffs
end Work2
