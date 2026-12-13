module

public import W15DiagConstants

@[expose] public section

/-! A uniform two-factor diagonal estimate. The Fourier half-width of either
factor is at most two, so the fixed outer comparison interval is [-3,3]. -/
open Finset MeasureTheory
open scoped ContDiff
namespace Work2.Arithmetic

theorem diag_pair_error {T : ℝ} (ht : 1<T) (hl : 1≤Real.log T)
    (b : Fin 2→ℝ) (G : Fin 2→ℝ→ℂ) {C C₁ : ℚ} (hC : 1≤C) (hC₁ : 1≤C₁)
    (hu : ∀i,b i≤2) (hG : ∀i x,‖G i x‖≤(C:ℝ)) (hd : ∀i, ContDiff ℝ 1 (G i))
    (hD : ∀i x, ‖deriv (G i) x‖≤(C₁:ℝ)) (hs : ∀i,Function.support (G i)⊆Set.Icc (-b i) (b i)) :
    ‖primeDiagonal T b G - mixedPairCovariance (G 0) (G 1)‖ ≤ (diagPairQ C C₁:ℝ)/Real.log T := by
  have h0 : 0≤(C:ℝ) := by exact_mod_cast zero_le_one.trans hC
  have h1 : 0≤(C₁:ℝ) := by exact_mod_cast zero_le_one.trans hC₁
  let H' (u : ℝ) := deriv (G 0) u*G 1 (-u) + G 0 u*(-deriv (G 1) (-u))
  have dh (u : ℝ) : HasDerivAt (fun u => G 0 u*G 1 (-u)) (H' u) u := by
    have h := ((hd 1).differentiable (by decide) (-u)).hasDerivAt.scomp u (hasDerivAt_neg' (x:=u))
    simpa [H',Function.comp_def] using! ((hd 0).differentiable (by decide) u).hasDerivAt.mul h
  have dc (i : Fin 2) : Continuous (deriv (G i)) := (hd i).continuous_deriv_one
  have hc : Continuous H' := ((dc 0).mul ((hd 1).continuous.comp continuous_neg)).add
    ((hd 0).continuous.mul ((dc 1).comp continuous_neg).neg)
  have bound (x : ℝ) : ‖H' x‖≤2*(C:ℝ)*(C₁:ℝ) := by
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,norm_neg]
    refine (add_le_add
      (mul_le_mul (hD 0 x) (hG 1 (-x)) (norm_nonneg _) h1)
      (mul_le_mul (hG 0 x) (hD 1 (-x)) (norm_nonneg _) h0)).trans_eq ?_
    ring
  have hh := primeDiagonal_two_covariance ht hl b G hs (by norm_num : (0:ℝ)≤3)
    (by linarith [hu 0]) (by positivity) H' dh hc (fun x _ => bound x)
  refine hh.trans_eq ?_
  unfold diagPairQ
  push_cast
  ring

#print axioms diag_pair_error
end Work2.Arithmetic
