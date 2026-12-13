module

public import W15PrimeConstants

@[expose] public section

/-! Quantitative smoothing for every selected subset with the same rational
bandwidth cap D, including the empty family and every singleton. -/
open Finset MeasureTheory
open scoped FourierTransform ContDiff
namespace Work2.Arithmetic
variable {A : Type*} [Fintype A]

omit [Fintype A] in
private theorem prod_four_le (s : Finset A) (f : A → ℝ) (hs : s.card ≤ 4)
    {K : ℝ} (hK : 1≤K) (hf : ∀ i, 0≤f i) (hu : ∀i, f i≤K) :
    (∏ i ∈ s, f i) ≤ K^4 := by
  refine (prod_le_prod₀ (s:=s) (fun i _ => hf i) (fun i _ => hu i)).trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ hK hs

theorem selected_off_rate (hn : Fintype.card A ≤ 4) {T : ℝ} (ht : 1<T)
    (b : A → ℝ) (G : A → ℝ → ℂ) {C D H : ℚ} (hC : 1≤C) (hD : D<2)
    (hband : (∑ i,b i)≤(D:ℝ)) (hb : ∀i, 0≤b i)
    (hs : ∀i, Function.support (G i) ⊆ Set.Icc (-b i) (b i))
    (hG : ∀i x, ‖G i x‖ ≤ (C:ℝ)) {w : ℝ → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hH : (∫ x : ℝ, ‖iteratedDeriv (integrationDepth D) w x‖) ≤ (H:ℝ))
    (s : Finset A) :
    ‖(T:ℂ)⁻¹ * (∫ x : ℝ, w (x/T) * ∏ i ∈ s, primeSeries T (G i) x)
      - primeDiagonal T (selectedFamily s b) (selectedFamily s G) * (∫ x : ℝ, w x)‖ ≤
      (2^(integrationDepth D) * (H:ℝ) * (8*(C:ℝ))^4)/T := by
  have hb' : (∑ j, selectedFamily s b j) ≤ (D:ℝ) := by
    rw [sum_selectedFamily]
    exact (sum_le_univ_sum_of_nonneg hb).trans hband
  have hupper (i : A) : b i ≤ 2 :=
    (single_le_sum (s:=univ) (f:=b) (fun i _ => hb i) (mem_univ i)).trans
      (hband.trans (by exact_mod_cast hD.le))
  have hC' : (1:ℝ) ≤ (C:ℝ) := by exact_mod_cast hC
  have hC₀ := zero_le_one.trans hC'
  have hpr (x : ℝ) :
      (∏ i ∈ s, primeSeries T (G i) x) = ∏ j, primeSeries T (selectedFamily s G j) x :=
    (prod_selectedFamily s (fun i => primeSeries T (G i) x)).symm
  simp_rw [hpr]
  refine (prime_off_diagonal_rational ht (selectedFamily s b) (fun _ => (C:ℝ))
    (fun i => hb _) (fun _ => hC₀) (selectedFamily s G) (fun i => hG _)
    (fun i => hs _) hw hc hD hb').trans ?_
  have hpos : 0 ≤ (H:ℝ) := (integral_nonneg (fun _ => norm_nonneg _)).trans hH
  apply div_le_div_of_nonneg_right _ (zero_le_one.trans ht.le)
  refine mul_le_mul (mul_le_mul_of_nonneg_left hH (by positivity)) ?_ ?_ (by positivity)
  · refine prod_four_le univ _ ?_ (by linarith) ?_ ?_
    · rw [card_univ, Fintype.card_fin]
      exact (card_le_univ s).trans hn
    · intro i
      exact mul_nonneg (mul_nonneg (by norm_num) (hb _)) hC₀
    · intro i
      exact mul_le_mul_of_nonneg_right (by linarith [show selectedFamily s b i ≤ 2 from hupper _]) hC₀
  · exact prod_nonneg fun i _ => mul_nonneg (mul_nonneg (by norm_num) (hb _)) hC₀

theorem fourier_mean_bound (g : SchwartzMap ℝ ℂ) {C : ℚ}
    (hg : ∀ x, ‖𝓕 (g : ℝ → ℂ) x‖ ≤ (C:ℝ)) : ‖∫ x, g x‖ ≤ (C:ℝ) := by
  simpa [Real.fourier_real_eq] using hg 0

variable [DecidableEq A]

theorem add_singletons_rate (hn : Fintype.card A ≤ 4) (c : A → ℂ)
    (P W : Finset A → ℂ) (z : ℂ) {C E : ℝ} (hC : 1≤C) (hc : ∀i, ‖c i‖ ≤ C)
    (hp : ∀s, ‖P s - W s * z‖ ≤ E) :
    ‖addSingletons c P - addSingletons c W * z‖ ≤ 16*C^4*E := by
  have hE := (norm_nonneg _).trans (hp ∅)
  unfold addSingletons
  rw [sum_mul,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hcard : Fintype.card (Finset A) ≤ 16 := by
    rw [Fintype.card_finset]
    exact (Nat.pow_le_pow_right (by decide : 0<2) hn).trans (by decide)
  calc
    _ ≤ ∑ _s : Finset A, C^4*E := by
      refine sum_le_sum fun s _ => ?_
      rw [mul_assoc, ← mul_sub, norm_mul, norm_prod]
      exact mul_le_mul
        (prod_four_le _ _ ((card_le_univ sᶜ).trans hn) hC (fun _ => norm_nonneg _) hc)
        (hp s) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

#print axioms selected_off_rate
#print axioms add_singletons_rate
#print axioms fourier_mean_bound

end Work2.Arithmetic
