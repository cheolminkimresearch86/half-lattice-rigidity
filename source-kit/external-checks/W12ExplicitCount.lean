module

/-
The proof of the pointwise Stirling bound is adapted from
Zeta23/GammaFacts/StirlingVert.lean, copyright 2026 Anthropic, PBC,
licensed under Apache-2.0. The witness is kept explicit for numerical use.
-/
public import W12CumulativeRvM
public import W12CountEndpoints
public import Zeta23.WeilEF.Effective

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Complex
namespace Work2.Arithmetic.CountBridge
open Zeta23 Zeta23.RvM

private theorem mu_error_explicit (τ : ℝ) (hτ : 1≤|τ|) :
    |mu τ-(1/(2*Real.pi))*Real.log (|τ|/(2*Real.pi))|≤ (20/(2*Real.pi))/τ^2 := by
  have hπ := Real.pi_pos
  have ht : 1 / 2 ≤ |τ / 2| := by rw [abs_div, abs_two]; linarith
  have h := Zeta23.StirlingVert.re_digamma_stirling' (a := 1 / 4) (by norm_num) (by norm_num) ht
  have hτ0 : 0 < |τ| := by linarith
  set D : ℝ := (Complex.digamma ((((1:ℝ) / 4 : ℝ)) + Complex.I * ((τ / 2 : ℝ) : ℂ))).re
    - Real.log |τ / 2| with hD
  have hD5 : |D| ≤ 5 / (τ / 2) ^ 2 := h
  -- μ τ − (1/2π)log(|τ|/2π) = (1/2π) · D
  have hlogs : Real.log (|τ| / (2 * Real.pi)) = Real.log |τ / 2| - Real.log Real.pi := by
    rw [abs_div, abs_two, Real.log_div hτ0.ne' (by positivity), Real.log_div hτ0.ne' two_ne_zero,
      Real.log_mul two_ne_zero hπ.ne']
    ring
  have key : Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))
      = (1 / (2 * Real.pi)) * D := by
    rw [Zeta23.MuFields.mu_eq τ, hlogs, hD]
    ring
  rw [key, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Real.pi))]
  calc 1 / (2 * Real.pi) * |D| ≤ 1 / (2 * Real.pi) * (5 / (τ / 2) ^ 2) := by gcongr
    _ = 20 / (2 * Real.pi) / τ ^ 2 := by field_simp; ring

private theorem backlund_coarse (t : ℝ) (ht : 8≤t) (hg : GoodHeight t) :
    |(∫ x in (1/2:ℝ)..2,logDeriv riemannZeta (x+t*I)).im|≤5000*Real.log t := by
  have h := backlund_horizontal_at t (by norm_num;linarith) hg
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
  norm_num only [max_eq_left zero_le_one,zero_add, mul_one]
  have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (0.9:ℝ)/0.8)
  norm_num at hlog
  have hi : 1/Real.log ((0.9:ℝ)/0.8) ≤ 9 := by
    apply (div_le_iff₀ (show 0<Real.log ((0.9:ℝ)/0.8) by apply Real.log_pos;norm_num)).2
    norm_num at * <;> linarith
  have hlog40 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<40)
  have h40 : |Real.log (6*(20/3:ℝ))|≤40 := by
    norm_num [abs_of_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤40))]
    linarith
  have hp := mul_le_mul hi (add_le_add_right h40 2) (by positivity)
    (by norm_num : (0:ℝ)≤9)
  have hi0 : 0≤1/Real.log ((0.9:ℝ)/0.8) := by apply div_nonneg zero_le_one;apply Real.log_nonneg;norm_num
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by positivity : 0≤1/Real.log ((0.9:ℝ)/0.8)*(|Real.log (6*(20/3:ℝ))|+2)+1)]

private theorem mu_log_coarse (t : ℝ) (ht : 1≤t) : |mu t|≤20*Real.log (t+3) := by
  have ht0 := zero_lt_one.trans_le ht
  have hs := mu_error_explicit t (by rwa [abs_of_pos ht0])
  rw [abs_of_pos ht0] at hs
  have hD : 20/(2*Real.pi)≤4 := by rw [div_le_iff₀ (by positivity)];linarith [Real.pi_gt_three]
  have hD0 : 0≤20/(2*Real.pi) := by positivity
  have hsq : 1≤t^2 := by nlinarith
  have hE := (div_le_self hD0 hsq).trans hD
  have hl : 1≤Real.log (t+3) := by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hlog := Real.log_le_log ht0 (by linarith : t≤t+3)
  have hconst : |Real.log (2*Real.pi)| ≤8 := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0<2*Real.pi), Real.pi_lt_four]
  have hmain : |(1/(2*Real.pi))*Real.log (t/(2*Real.pi))|≤Real.log t+8 := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<1/(2*Real.pi)),Real.log_div ht0.ne' (by positivity)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (by rw [div_le_one (by positivity)];linarith [Real.pi_gt_three])).trans
    exact (abs_sub _ _).trans (add_le_add (abs_of_nonneg (Real.log_nonneg ht)).le hconst)
  have he := abs_add_le (mu t-(1/(2*Real.pi))*Real.log (t/(2*Real.pi))) ((1/(2*Real.pi))*Real.log (t/(2*Real.pi)))
  rw [sub_add_cancel] at he;linarith

private theorem countToNine : (Ncount 0 9:ℝ)≤9*(540000000*12) := by
  have h (n : ℕ) (hn : n≤9) : (Ncount 0 (n:ℝ):ℝ)≤n*(540000000*12) := by
    induction n with
    | zero =>
      have he : zerosIn 0 0 = ∅ := by
        ext z
        simp only [zerosIn,Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
        exact fun hz => (not_lt_of_ge hz.2.2) hz.2.1
      simp [Ncount,he]
    | succ n ih =>
      have hd := Zeta23.WeilEF.zeta_local_zero_count_explicit (n:ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg n)] at hd
      have hlog := Real.log_le_sub_one_of_pos (by positivity : 0<(n:ℝ)+3)
      have he := Ncount_add (Nat.cast_nonneg (α:=ℝ) n) (by linarith : (n:ℝ)≤n+1)
      rw [Nat.cast_succ,he,Nat.cast_add]
      have hn9 : (n:ℝ)≤9 := by exact_mod_cast Nat.le_of_succ_le hn
      linarith [ih (Nat.le_of_succ_le hn)]
  simpa using h 9 (by decide)

theorem actual_explicit_cumulative (T : ℝ) (ht : 10≤T) :
    |(Ncount 0 T:ℝ)-countMain T| ≤ 1000000000000*Real.log T := by
  obtain ⟨B,hB,hg⟩ := exists_goodHeight 8
  have hB9 : B≤9 := by linarith [hB.2]
  have hB8 := hB.1
  have hb0 : 0<B := by linarith
  have h := cumulative_fixed_height gammaFacts hB8 hg (by linarith : B<T) exists_goodHeight
    (fun t ht => backlund_coarse t (hB8.trans ht)) vertical_two (by
      intro b u hb hbu hgb hgu
      rw [N_eq_halfContour_completedZeta hb hbu hgb hgu,halfContour_completedZeta_split hb hbu hgb hgu,
        add_im,mul_add,gamma_side (zero_lt_one.trans_le hb) (zero_lt_one.trans (hb.trans_lt hbu)),add_sub_cancel_right])
    mu_error_explicit (by norm_num : (0:ℝ)<20) mu_log_coarse (by norm_num : (1:ℝ)≤540000000) Zeta23.WeilEF.zeta_local_zero_count_explicit
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
  have hn : (Ncount 0 B:ℝ)≤9*(540000000*12) := (show (Ncount 0 B:ℝ)≤(Ncount 0 9:ℝ) by exact_mod_cast Ncount_mono le_rfl hB9).trans countToNine
  have hl := Real.log_le_sub_one_of_pos hb0
  have hd : 1≤B/(2*Real.pi) := by rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_four]
  have hdu : B/(2*Real.pi)≤9 := (div_le_self hb0.le (by linarith [Real.pi_gt_three])).trans hB9
  have hlu := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hd)
  have hl0 := Real.log_nonneg hd
  have hnum : |B*Real.log (B/(2*Real.pi))-B|≤90 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos hb0,abs_of_nonneg hl0]
    nlinarith [mul_le_mul hB9 (by linarith : Real.log (B/(2*Real.pi))≤8) hl0 (by norm_num : (0:ℝ)≤9)]
  have hmain : |countMain B|≤90 := by
    rw [countMain,abs_div,abs_of_pos (by positivity : 0<2*Real.pi)]
    exact (div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans hnum
  have hbase := (abs_sub (Ncount 0 B:ℝ) (countMain B)).trans
    (add_le_add (show |(Ncount 0 B:ℝ)|≤9*(540000000*12) by rwa [abs_of_nonneg (Nat.cast_nonneg _)]) hmain)
  have hD : |20/(2*Real.pi)|/B ≤ 4 := by
    rw [abs_of_pos (by positivity : (0:ℝ)<20/(2*Real.pi))]
    apply (div_le_self (by positivity) (by linarith)).trans
    rw [div_le_iff₀ (by positivity)];linarith [Real.pi_gt_three]
  rw [abs_of_nonneg (by norm_num : (0:ℝ)≤5000)]
  linarith [Real.pi_lt_four]

#print axioms actual_explicit_cumulative
end Work2.Arithmetic.CountBridge
