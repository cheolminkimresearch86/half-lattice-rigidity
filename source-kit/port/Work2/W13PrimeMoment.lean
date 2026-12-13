module

public import Work2.W13PrimeWickClosure
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-! Limit of the original signed Mangoldt series at arbitrary order in the
strict total bandwidth. This stage uses continuously differentiable compact
frequency functions and a smooth compactly supported height window. -/
noncomputable section
open Finset Classical Filter MeasureTheory Set
open scoped Topology ContDiff
namespace Work2.Arithmetic

local instance {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _
local instance (A : Type*) [Finite A] : Fintype (Setoid A) := Fintype.ofFinite _

def mixedPairCovariance (F G : ℝ→ℂ) : ℂ := ∫ u : ℝ, ((|u|:ℝ):ℂ)*(F u*G (-u))

/-- Each equivalence relation has one contribution if all its fibers have
cardinality two. The representative ordering in each fiber is chosen using
a finite equivalence; this order does not enter the finite mode diagonal. -/
def mixedWick {n : ℕ} (G : Fin n→ℝ→ℂ) : ℂ :=
  ∑ s : Setoid (Fin n), if h : IsPairPartition s then
    ∏ c : Quotient s, let e := (Fintype.equivFinOfCardEq (h c)).symm
      mixedPairCovariance (G (e 0).val) (G (e 1).val) else 0

private theorem converging_pair (b : Fin 2→ℝ) (G : Fin 2→ℝ→ℂ) (hb : ∀i,0≤b i)
    (hG : ∀i,ContDiff ℝ 1 (G i)) (hs : ∀i,Function.support (G i)⊆Icc (-b i) (b i)) :
    Tendsto (fun T => primeDiagonal T b G) atTop (𝓝 (mixedPairCovariance (G 0) (G 1))) := by
  let U := b 0+1
  let H (u : ℝ) := G 0 u*G 1 (-u)
  have hH : ContDiff ℝ 1 H := (hG 0).mul ((hG 1).comp contDiff_neg)
  obtain ⟨D,hD⟩ := (isCompact_Icc (α:=ℝ) (a:=-U) (b:=U)).exists_bound_of_continuousOn hH.continuous_deriv_one.continuousOn
  have he : ∀ᶠ t : ℝ in atTop,‖primeDiagonal t b G-mixedPairCovariance (G 0) (G 1)‖ ≤
      ((10*U+128)*(2*max 0 D)*U)/(Real.log t) := by
    filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with t ht hl
    have hU : 0≤U := by dsimp [U];linarith [hb 0]
    have hf := primeDiagonal_two_covariance ht hl b G hs hU (show b 0<U by dsimp [U];linarith)
      (le_max_left 0 D) (deriv H) (fun x => (hH.differentiable (by decide)).differentiableAt.hasDerivAt)
      hH.continuous_deriv_one (fun x hx => (hD x hx).trans (le_max_right _ _))
    exact hf.trans_eq (by ring)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) he
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)

private theorem finite_wick_limit {n : ℕ} (b : Fin n→ℝ) (G : Fin n→ℝ→ℂ)
    (hb : ∀i,0≤b i) (hG : ∀i,ContDiff ℝ 1 (G i))
    (hs : ∀i,Function.support (G i) ⊆ Icc (-b i) (b i)) :
    Tendsto (fun T => finitePrimeWick T b G) atTop (𝓝 (mixedWick G)) := by
  unfold finitePrimeWick mixedWick
  apply tendsto_finsetSum
  intro s _
  by_cases hp : IsPairPartition s
  · simp only [if_pos hp,dif_pos hp]
    apply tendsto_finsetProd
    intro c _
    let e := (Fintype.equivFinOfCardEq (hp c)).symm
    have he (t : ℝ) : (∑ p,blockRow t b G s c p) =
        primeDiagonal t (fun k => b (e k).val) (fun k => G (e k).val) := by
      unfold blockRow
      simp_rw [←localPrimeRow_reindex e]
      apply pair_local_total
      exact single_le_sum (f:=fun i => ⌊t^(b i)⌋₊) (fun _ _ => Nat.zero_le _) (mem_univ (e 0).val)
    simp_rw [he]
    exact converging_pair _ _ (fun k => hb (e k).val) (fun k => hG (e k).val) (fun k => hs (e k).val)
  · simp only [if_neg hp,dif_neg hp];exact tendsto_const_nhds

theorem prime_diagonal_mixed_limit {n : ℕ} (b C : Fin n→ℝ) (G : Fin n→ℝ→ℂ)
    (hb : ∀i,0≤b i) (hG : ∀i x,‖G i x‖≤C i)
    (hd : ∀i,ContDiff ℝ 1 (G i)) (hs : ∀i,Function.support (G i) ⊆ Icc (-b i) (b i)) :
    Tendsto (fun T => primeDiagonal T b G) atTop (𝓝 (mixedWick G)) := by
  have h := (arbitrary_prime_diagonal_wick b C G hb (fun i x => hG i x)).add (finite_wick_limit b G hb hd hs)
  simpa only [zero_add,sub_add_cancel] using h

theorem prime_series_mixed_limit {n : ℕ} (b C : Fin n→ℝ) (G : Fin n→ℝ→ℂ) (hb : ∀i,0≤b i)
    (hG : ∀i x,‖G i x‖≤C i) (hd : ∀i,ContDiff ℝ 1 (G i))
    (hs : ∀i, Function.support (G i) ⊆ Icc (-b i) (b i))
    {h : ℝ→ℂ} (hw : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) {D : ℚ}
    (hD : D<2) (hband : (∑ i,b i)≤(D:ℝ)) :
    Tendsto (fun T : ℝ => (T:ℂ)⁻¹*(∫ s : ℝ,h (s/T)*∏ i,primeSeries T (G i) s))
      atTop (𝓝 (mixedWick G*(∫ x : ℝ,h x))) := by
  let E (T : ℝ) := (T:ℂ)⁻¹*(∫ s : ℝ,h (s/T)*∏ i,primeSeries T (G i) s)
  let P (T : ℝ) := primeDiagonal T b G*(∫ x : ℝ,h x)
  have hC (i) := (norm_nonneg _).trans (hG i 0)
  have hdiff : Tendsto (fun T => E T-P T) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    · filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT using
        prime_off_diagonal_rational hT b C hb hC G hG hs hw hc hD hband
    · exact tendsto_const_nhds.div_atTop tendsto_id
  have hp := (prime_diagonal_mixed_limit b C G hb hG hd hs).mul_const (∫ x : ℝ,h x)
  simpa only [P,sub_add_cancel,zero_add] using hdiff.add hp

#print axioms prime_series_mixed_limit
end Work2.Arithmetic
