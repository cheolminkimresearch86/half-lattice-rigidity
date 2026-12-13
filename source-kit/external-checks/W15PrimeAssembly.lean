module

public import W15PrimeSubset

@[expose] public section

/-! The finite mean expansion at the original total bandwidth. The diagonal
input below is instantiated by the actual estimate in W15PrimeRate. -/
open Finset MeasureTheory
open scoped FourierTransform ContDiff
namespace Work2.Arithmetic

theorem prime_ordinary_rate_of_diagonal
    (hdiag : ∀ {n : ℕ}, n≤4 → ∀ {T : ℝ}, 1<T → 1≤Real.log T →
      ∀ (b : Fin n→ℝ) (G : Fin n→ℝ→ℂ) {C C₁ : ℚ}, 1≤C → 1≤C₁ →
        (∀i,0≤b i) → (∀i,b i≤2) → (∀i x,‖G i x‖≤(C:ℝ)) →
        (∀i, ContDiff ℝ 1 (G i)) → (∀i x, ‖deriv (G i) x‖≤(C₁:ℝ)) →
        (∀i,Function.support (G i)⊆Set.Icc (-b i) (b i)) →
        ‖primeDiagonal T b G - mixedWick G‖ ≤ (diagErrorQ C C₁:ℝ)/Real.log T)
    {A : Type*} [Fintype A] [DecidableEq A] (hn : Fintype.card A ≤ 4)
    {T : ℝ} (ht : 1<T) (hl : 1≤Real.log T) (b : A → ℝ) (g : A → SchwartzMap ℝ ℂ)
    {C C₁ D H : ℚ} (hC : 1≤C) (h1 : 1≤C₁) (hD : D<2) (hband : (∑ i,b i)≤(D:ℝ))
    (hb : ∀i, 0≤b i) (hs : ∀i, tsupport (𝓕 (g i : ℝ→ℂ)) ⊆ Set.Icc (-b i) (b i))
    (hG : ∀i x, ‖𝓕 (g i : ℝ→ℂ) x‖ ≤ (C:ℝ))
    (hG' : ∀i x, ‖deriv (𝓕 (g i : ℝ→ℂ)) x‖ ≤ (C₁:ℝ))
    {w : ℝ→ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hw1 : ‖∫ x : ℝ, w x‖ ≤ 1)
    (hH : (∫ x : ℝ, ‖iteratedDeriv (integrationDepth D) w x‖) ≤ (H:ℝ)) :
    ‖(T:ℂ)⁻¹ * (∫ x : ℝ, w (x/T) * ∏ i, physicalPrimeApprox (g i) T x)
      - sineOrdinaryFrequencyMoment (fun i => ∫ y,g i y) (fun i => 𝓕 (g i : ℝ→ℂ)) *
        (∫ y : ℝ,w y)‖ ≤ (primeOrdinaryQ C C₁:ℝ)/Real.log T + (primeOffQ C D H:ℝ)/T := by
  let G (i : A) := 𝓕 (g i : ℝ→ℂ)
  let c (i : A) := ∫ y, g i y
  let z := ∫ y : ℝ, w y
  have hs' (i) : Function.support (G i) ⊆ Set.Icc (-b i) (b i) :=
    (subset_tsupport _).trans (hs i)
  have hsum : (∑ i,b i)<2 := hband.trans_lt (by exact_mod_cast hD)
  have hupper (i : A) : b i ≤ 2 :=
    (single_le_sum (s:=univ) (f:=b) (fun i _ => hb i) (mem_univ i)).trans hsum.le
  have hd (i : A) : ContDiff ℝ 1 (G i) :=
    (𝓕 (g i) : SchwartzMap ℝ ℂ).smooth 1
  have hm (i : A) : ‖c i‖ ≤ (C:ℝ) := fourier_mean_bound _ (hG i)
  have hC' : (1:ℝ) ≤ (C:ℝ) := by exact_mod_cast hC
  let p (i : A) := primeSeries T (G i)
  let E := (diagErrorQ C C₁:ℝ) / Real.log T
  let F := (2^(integrationDepth D) * (H:ℝ) * (8*(C:ℝ))^4)/T
  have bound (s : Finset A) :
      ‖(T:ℂ)⁻¹ * (∫ x : ℝ, w (x/T) * ∏ i ∈ s,p i x) -
        mixedWick (selectedFamily s G) * z‖ ≤ E + F := by
    let P := primeDiagonal T (selectedFamily s b) (selectedFamily s G)
    let W := mixedWick (selectedFamily s G)
    have ho := selected_off_rate hn ht b G hC hD hband hb hs' hG hw hc hH s
    have hDg : ‖P-W‖ ≤ E := hdiag ((card_le_univ s).trans hn) ht hl
      (selectedFamily s b) (selectedFamily s G) hC h1
      (fun i => hb _) (fun i => hupper _) (fun i => hG _) (fun i => hd _)
      (fun i => hG' _) (fun i => hs' _)
    rw [add_comm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P*z) _).trans (add_le_add ho ?_)
    rw [← sub_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw1).trans hDg
  change ‖(T:ℂ)⁻¹ * (∫ x : ℝ, w (x/T) * ∏ i,(c i + p i x)) -
    sineOrdinaryFrequencyMoment c G * z‖ ≤ _
  rw [sine_ordinary_frequency_wick b _ _ hb hsum hs',partialMatchingSum,
    smoothed_prod_add_singletons c p (zero_lt_one.trans ht).ne' hw.continuous hc
      (fun i => primeSeries_continuous_of_band ht _ (hs' i))]
  refine (add_singletons_rate hn c _ _ z hC' hm bound).trans_eq ?_
  unfold primeOrdinaryQ primeOffQ E F
  push_cast
  rw [mul_add,←mul_div_assoc,←mul_div_assoc]

#print axioms prime_ordinary_rate_of_diagonal
end Work2.Arithmetic
