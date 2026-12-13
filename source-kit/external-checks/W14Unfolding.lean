module

public import W14Cumulative

@[expose] public section

/-! A quantitative nonlinear unfolding estimate. Coordinatewise order-six
envelopes for F and its derivative suffice at every arity. The proof uses
the signed global chord estimate and the local logarithmic derivative bound. -/
open Set Filter MeasureTheory Finset
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W10 Work2.Model

theorem sixth_fourth {n : ℕ} (x : Coordinates n) :
    (∏ i,(1+‖x i‖)^(-(6:ℝ))) ≤ ∏ i,(1+‖x i‖)^(-(4:ℝ)) := by
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ =>
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (x i)]) (by norm_num))

theorem coordinate_tail {n : ℕ} (x : Coordinates n) :
    (∏ i,(1+‖x i‖)^(-(6:ℝ))) * (1+‖x‖) ≤ ∏ i,polyWeight (x i) := by
  let f (i) := 1/(1+‖x i‖)^2
  have hf i : 0≤f i := by unfold f; positivity
  have hu i : f i≤1 := (div_le_one (by positivity : 0<(1+‖x i‖)^2)).mpr
    (one_le_pow₀ (by linarith [norm_nonneg (x i)]))
  have hsplit (i) : (1+‖x i‖)^(-(6:ℝ)) = f i*polyWeight (x i) := by
    rw [Real.rpow_neg (by positivity),show (1+‖x i‖)^(6:ℝ)=(1+‖x i‖)^6 from Real.rpow_natCast _ 6]
    dsimp [f,polyWeight,Real.norm_eq_abs]
    field_simp
  have hw : (∏ i,f i)*(1+‖x‖)≤1 := by
    have hn : 0≤∏ i,f i := prod_nonneg fun i _ => hf i
    by_cases hc : (∏ i,f i) = 0
    · simp [hc]
    have hp : 0<∏ i,f i := lt_of_le_of_ne hn (Ne.symm hc)
    have hv : (∏ i,f i)≤1 := prod_le_one₀ (fun i _ => hf i) (fun i _ => hu i)
    rw [mul_comm,←le_div_iff₀ hp,←le_sub_iff_add_le']
    apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by simpa)))).mpr
    intro i
    rw [le_sub_iff_add_le',le_div_iff₀ hp,←mul_prod_erase _ _ (mem_univ i)]
    have hz := prod_le_one₀ (s:=univ.erase i) (fun j _ => hf j) (fun j _ => hu j)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (hf i))
      (show 0≤1+‖x i‖ by positivity)).trans
    unfold f
    rw [mul_one,mul_one_div,div_le_one (by positivity)]
    nlinarith [norm_nonneg (x i)]
  simp_rw [hsplit]
  rw [prod_mul_distrib,mul_right_comm]
  exact mul_le_of_le_one_left (prod_nonneg fun _ _ => polyWeight_nonneg _) hw

theorem envelope_transport {n : ℕ} (x y : Coordinates n) {R : ℝ} (hr : 0<R)
    (hxy : ∀ i,1+‖x i‖ ≤ R*(1+‖y i‖)) :
    (∏ i,(1+‖y i‖)^(-(6:ℝ))) * (1+‖x‖) ≤ R^(6*n) * ∏ i,polyWeight (x i) := by
  have ht (i) : (1+‖y i‖)^(-(6:ℝ)) ≤ R^6 * (1+‖x i‖)^(-(6:ℝ)) := by
    rw [Real.rpow_neg (by positivity),Real.rpow_neg (by positivity),
      show (1+‖x i‖)^(6:ℝ)=(1+‖x i‖)^6 from Real.rpow_natCast _ 6,
      show (1+‖y i‖)^(6:ℝ)=(1+‖y i‖)^6 from Real.rpow_natCast _ 6,
      ← div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hxy i) _
  have hh := prod_le_prod₀ (s:=univ) (fun _ _ => by positivity) (fun i _ => ht i)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul] at hh
  refine (mul_le_mul_of_nonneg_right hh (show 0≤1+‖x‖ by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (coordinate_tail x) (by positivity)

private theorem local_transport {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ)
    {D b : ℝ} (hD : 0≤D) (hd : ∀ x, ‖fderiv ℝ F x‖ ≤ D*∏ i,(1+‖x i‖)^(-(6:ℝ)))
    (x z : Coordinates n) (hb : 0≤b) (hub : b≤1/2)
    (hxz : ∀ i, ‖z i-x i‖ ≤ b*‖x i‖) :
    ‖F z-F x‖ ≤ (D*2^(6*n))*b*∏ i,polyWeight (x i) := by
  let P := ∏ i,polyWeight (x i)
  have hP : 0≤P := prod_nonneg (fun _ _ => polyWeight_nonneg _)
  let C := D*2^(6*n)*P/(1+‖x‖)
  have hC : 0≤C := by unfold C; positivity
  have hnorm : ‖z-x‖≤b*‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    exact fun i => (hxz i).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) hb)
  have hG (y : Coordinates n) (hy : y∈segment ℝ x z) : ‖fderiv ℝ F y‖≤C := by
    have hxy (i) : 1+‖x i‖≤2*(1+‖y i‖) := by
      have hyi : y i∈segment ℝ (x i) (z i) := by
        obtain ⟨a,c,ha,hc,he,rfl⟩ := hy
        exact ⟨a,c,ha,hc,he,rfl⟩
      have h := norm_sub_norm_le (x i) (y i)
      rw [norm_sub_rev] at h
      linarith [h.trans (norm_sub_le_of_mem_segment hyi),hxz i,
        mul_le_mul_of_nonneg_right hub (norm_nonneg (x i))]
    apply (hd y).trans
    unfold C
    rw [le_div_iff₀ (by positivity),mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (envelope_transport x y (by norm_num) hxy) hD
  have hdiff := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
    (fun x _ => F.differentiableAt) hG (convex_segment x z)
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  have hlen := hnorm.trans (show b*‖x‖≤b*(1+‖x‖) by linarith)
  apply (hdiff.trans (mul_le_mul_of_nonneg_left hlen hC)).trans_eq
  unfold C P
  field_simp

/-- Only rational arithmetic is used in this coefficient. -/
def unfoldingQ (n : ℕ) (K D : ℚ) : ℚ :=
  3*(D*2^(6*n)) + (K*4^(6*n)+K)

theorem unfoldingQ_nonneg (n : ℕ) {K D : ℚ} (hK : 0≤K) (hD : 0≤D) : 0≤unfoldingQ n K D := by
  unfold unfoldingQ; positivity

theorem nonlinear_unfolding_bound {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ)
    {K D : ℚ} (hK : 0≤K) (hD : 0≤D)
    (hf : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ)))
    (hd : ∀ x, ‖fderiv ℝ F x‖ ≤ (D:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ)))
    (T s : ℝ) (t : Fin n → ℝ) (hT : 4*Real.pi≤T) (hl : 7≤Real.log T) (hs : s∈Icc T (2*T)) :
    let x : Coordinates n := fun i => physical T (t i) s
    let z : Coordinates n := fun i => phi (t i)-phi s
    ‖F z-F x‖ ≤ (unfoldingQ n K D:ℝ)/Real.log T * ∏ i,polyWeight (x i) := by
  intro x z
  have hp : 0<T := by linarith [Real.pi_pos]
  have hlog : 0<Real.log T := by linarith
  have hk : 0≤(K:ℝ) := by exact_mod_cast hK
  have hd' : 0≤(D:ℝ) := by exact_mod_cast hD
  have hP : 0≤∏ i,polyWeight (x i) := prod_nonneg (fun _ _ => polyWeight_nonneg _)
  unfold unfoldingQ
  push_cast
  by_cases hall : ∀ i,t i∈Icc (T/2) (3*T)
  · have hz (i) : ‖z i-x i‖≤3/Real.log T*‖x i‖ := by
      simp only [Real.norm_eq_abs]
      have H := local_unfolding (by linarith [Real.pi_gt_three] : 2≤T) hlog hs (hall i)
      have h3 : 1+Real.log 3≤3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
      exact H.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h3 hlog.le) (abs_nonneg _))
    apply (local_transport F hd' hd x z (by positivity)
      ((div_le_iff₀ hlog).mpr (by linarith)) hz).trans
    apply mul_le_mul_of_nonneg_right _ hP
    rw [←mul_div_assoc,mul_comm _ (3:ℝ)]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hlog.le
  · push Not at hall
    obtain ⟨i,hi⟩ := hall
    have hbig : T/2 ≤ |t i-s| := by
      by_contra hn
      have hh := abs_lt.mp (lt_of_not_ge hn)
      exact hi ⟨by linarith [hs.1,hh.1],by linarith [hs.2,hh.2]⟩
    have hx : Real.log T≤1+‖x‖ := by
      apply le_trans _ (le_add_of_nonneg_of_le zero_le_one (norm_le_pi_norm x i))
      change Real.log T≤|(t i-s)*Real.log T/(2*Real.pi)|
      rw [abs_div,abs_mul,abs_of_pos hlog,abs_of_pos (show 0<2*Real.pi by positivity),
        le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hbig hlog.le,mul_le_mul_of_nonneg_right hT hlog.le]
    have hzx (j) : 1+‖x j‖≤4*(1+‖z j‖) := by
      simp only [Real.norm_eq_abs]
      have hg := global_unfolding (by linarith : 4≤Real.log T) hp hs.1 (t j)
      change |x j|/4≤|z j| at hg
      linarith
    have hz := envelope_transport x z (by norm_num : 0<(4:ℝ)) hzx
    rw [div_mul_eq_mul_div,le_div_iff₀ hlog]
    refine (mul_le_mul ((_root_.norm_sub_le _ _).trans (add_le_add (hf z) (hf x))) hx hlog.le
      (by positivity)).trans ?_
    rw [add_mul,mul_assoc,mul_assoc]
    apply (add_le_add (mul_le_mul_of_nonneg_left hz hk)
      (mul_le_mul_of_nonneg_left (coordinate_tail x) hk)).trans
    rw [←mul_assoc,←add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hP

#print axioms nonlinear_unfolding_bound
end Work2.Arithmetic.CountBridge
