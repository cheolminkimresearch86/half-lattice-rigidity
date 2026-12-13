module

public import Work2.W9Unfolding
public import Work2.W9CellWeights
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! One extra power in the Schwartz envelope controls both the local Taylor
error and tuples containing an ordinate outside the local height range. -/
noncomputable section
open Set Finset
namespace Work2.Arithmetic
open Model W10

private theorem radial_decay {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SchwartzMap (Coordinates n) E) (d : ℕ) :
    ∃ K : ℝ,0≤K ∧ ∀ x, ‖F x‖*(1+‖x‖)^d ≤ K := by
  let A := SchwartzMap.seminorm ℝ 0 0 F
  let B := SchwartzMap.seminorm ℝ d 0 F
  refine ⟨2^d*(A+B),by dsimp [A,B];positivity,?_⟩
  intro x
  have h := pow_mul_le_of_le_of_pow_mul_le (k:=0) (l:=d)
    (norm_nonneg x) (norm_nonneg (F x)) (F.norm_le_seminorm ℝ x)
    (by simpa [B] using F.norm_pow_mul_le_seminorm ℝ d x)
  simp only [pow_zero,one_mul,Real.rpow_neg (show 0≤1+‖x‖ by positivity),Real.rpow_natCast,
    ←div_eq_mul_inv] at h
  exact (le_div_iff₀ (by positivity)).mp h

private theorem radial_perturb {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (d : ℕ) :
    ∃ K : ℝ,0≤K ∧ ∀ (x z : Coordinates n) (b : ℝ), 0≤b → b≤1/2 → ‖z-x‖≤b*‖x‖ →
      ‖F z-F x‖*(1+‖x‖)^d ≤ K*b := by
  obtain ⟨A,hA,hD⟩ := radial_decay (SchwartzMap.fderivCLM ℝ (Coordinates n) ℂ F) (d+1)
  refine ⟨A*2^(d+1),by positivity,?_⟩
  intro x z b hb hb' hzx
  let C := A*2^(d+1)/(1+‖x‖)^(d+1)
  have hC : 0≤C := by dsimp [C];positivity
  have hG (y : Coordinates n) (hy : y∈segment ℝ x z) : ‖fderiv ℝ F y‖≤C := by
    have hnx : 1+‖x‖≤2*(1+‖y‖) := by
      have a := norm_sub_le_of_mem_segment hy
      have d := norm_sub_norm_le y x
      have d' := norm_sub_norm_le x y
      rw [norm_sub_rev x y] at d'
      nlinarith [mul_le_mul_of_nonneg_right hb' (norm_nonneg x)]
    have H := pow_le_pow_left₀ (show 0≤1+‖x‖ by positivity) hnx (d+1)
    rw [mul_pow] at H
    apply (le_div_iff₀ (by positivity : 0<(1+‖x‖)^(d+1))).mpr
    calc _ ≤ ‖fderiv ℝ F y‖*(2^(d+1)*(1+‖y‖)^(d+1)) :=
             mul_le_mul_of_nonneg_left H (norm_nonneg _)
         _ = (‖fderiv ℝ F y‖*(1+‖y‖)^(d+1))*2^(d+1) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (hD y) (by positivity)
  have hdiff := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
    (fun x _ => F.differentiableAt) hG (convex_segment x z) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  have hbnd := hdiff.trans (mul_le_mul_of_nonneg_left hzx hC)
  have hh := mul_le_mul_of_nonneg_left (show b*‖x‖≤b*(1+‖x‖) by linarith) hC
  apply (mul_le_mul_of_nonneg_right (hbnd.trans hh) (show 0≤(1+‖x‖)^d by positivity)).trans_eq
  dsimp [C]; rw [pow_succ];field_simp <;> ring

private theorem radial_far {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) (d : ℕ) :
    ∃ K : ℝ,0≤K ∧ ∀ x z : Coordinates n, ‖x‖≤4*‖z‖ →
      ‖F z-F x‖*(1+‖x‖)^(d+1) ≤ K := by
  obtain ⟨A,hA,hD⟩ := radial_decay F (d+1)
  refine ⟨A*4^(d+1)+A,by positivity,?_⟩
  intro x z h
  have hh := pow_le_pow_left₀ (show 0≤1+‖x‖ by positivity) (show 1+‖x‖≤4*(1+‖z‖) by linarith) (d+1)
  rw [mul_pow] at hh
  apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (show 0≤(1+‖x‖)^(d+1) by positivity)).trans
  rw [add_mul]
  apply add_le_add _ (hD x)
  apply (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans
  calc _ = (‖F z‖*(1+‖z‖)^(d+1))*4^(d+1) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (hD z) (by positivity)

private theorem product_weight_lower {n : ℕ} (x : Coordinates n) :
    1/(1+‖x‖)^(4*n) ≤ ∏ i,polyWeight (x i) := by
  have hf : ∀ i, 1/(1+‖x‖)^4 ≤ polyWeight (x i) := by
    intro i;unfold polyWeight;rw [←Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_le_pi_norm x i) 1) 4)
  have hh := Finset.prod_le_prod₀ (s:=Finset.univ) (fun _ _ => show 0≤1/(1+‖x‖)^4 by positivity)
    (fun i _ => hf i)
  simpa [div_pow,←pow_mul] using hh

theorem schwartz_unfolding_error {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) :
    ∃ K : ℝ,0≤K ∧ ∀ (T s : ℝ) (t : Fin n→ℝ), 4*Real.pi≤T → 7≤Real.log T → s∈Icc T (2*T) →
      let x : Coordinates n := fun i => physical T (t i) s
      let z : Coordinates n := fun i => phi (t i)-phi s
      ‖F z-F x‖ ≤ K/Real.log T * ∏ i,polyWeight (x i) := by
  obtain ⟨A,hA,ha⟩ := radial_perturb F (4*n)
  obtain ⟨B,hB,hb⟩ := radial_far F (4*n)
  refine ⟨3*A+B,by positivity,?_⟩
  intro T s t hT hl hs x z
  have hTp : 0<T := by linarith [Real.pi_pos]
  have hlog : 0<Real.log T := by linarith
  have hxz : ‖x‖≤4*‖z‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hg := global_unfolding (by linarith : 4≤Real.log T) hTp hs.1 (t i)
    change |x i|/4≤|z i| at hg
    rw [← Real.norm_eq_abs,← Real.norm_eq_abs] at hg
    linarith [norm_le_pi_norm z i]
  have hrad : ‖F z-F x‖*(1+‖x‖)^(4*n) ≤ (3*A+B)/Real.log T := by
    by_cases hall : ∀ i,t i∈Icc (T/2) (3*T)
    · have hdiff : ‖z-x‖≤(3/Real.log T)*‖x‖ := by
        apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
        intro i
        have H := local_unfolding (by linarith [Real.pi_gt_three] : 2≤T) hlog hs (hall i)
        have h3 : 1+Real.log 3≤3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
        exact H.trans (mul_le_mul (div_le_div_of_nonneg_right h3 hlog.le) (norm_le_pi_norm x i)
          (abs_nonneg _) (by positivity))
      apply (ha x z _ (by positivity) ((div_le_iff₀ hlog).mpr (by linarith)) hdiff).trans
      rw [←mul_div_assoc];gcongr;linarith
    · push_neg at hall
      obtain ⟨i,hi⟩ := hall
      have hbig : T/2 ≤ |t i-s| := by
        by_contra hn
        have hh := abs_lt.mp (lt_of_not_ge hn)
        exact hi ⟨by linarith [hs.1,hh.1],by linarith [hs.2,hh.2]⟩
      have hx : Real.log T≤‖x‖ := by
        apply le_trans _ (norm_le_pi_norm x i)
        change Real.log T≤|(t i-s)*Real.log T/(2*Real.pi)|
        rw [abs_div,abs_mul,abs_of_pos hlog,abs_of_pos (show 0<2*Real.pi by positivity),
          le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hbig hlog.le,mul_le_mul_of_nonneg_right hT hlog.le]
      have H := hb x z hxz
      rw [pow_succ,←mul_assoc] at H
      apply (le_div_iff₀ hlog).mpr
      have hmul := mul_le_mul_of_nonneg_left (show Real.log T≤1+‖x‖ by linarith)
        (show 0≤‖F z-F x‖*(1+‖x‖)^(4*n) by positivity)
      linarith
  have hp : 0<(1+‖x‖)^(4*n) := by positivity
  apply ((le_div_iff₀ hp).mpr hrad).trans
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [one_div] using product_weight_lower x

#print axioms schwartz_unfolding_error
end Work2.Arithmetic
