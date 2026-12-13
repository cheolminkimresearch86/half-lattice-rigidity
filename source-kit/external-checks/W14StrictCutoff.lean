module

public import W14PhysicalCutoff
public import Work2.W14TensorBounds

meta import W14PhysicalCutoff
meta import Work2.W14TensorBounds

@[expose] public section

/-! Replacing the derivative envelope by a strict-band estimate. Split the
scaled physical tuple at radius m. Inside, Fourier recovery gives a uniform
Lipschitz bound. Outside, a spare power of the order-six envelope pays 1/m.
All coefficients are computed from the existing periodization decay bound. -/
open Set Filter MeasureTheory Finset
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W10 Work2.Model

def strictLip (n : ℕ) (K : ℚ) : ℕ := 16*n*tensorB n K

theorem strict_lipschitz {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) {K : ℚ}
    (hK : 0≤K) (hf : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ)))
    (hs : StrictTest F) (x z : Coordinates n) :
    ‖F z-F x‖ ≤ (strictLip n K:ℝ)*‖z-x‖ := by
  have hu (ξ) (hξ : ξ∈Function.support (fourier F)) : bandwidth ξ≤2 :=
    (show bandwidth ξ<2 from hs.2 (subset_tsupport _ hξ)).le
  have hw : bandwidth (z-x)≤(n:ℝ)*‖z-x‖ := by
    have hh := sum_le_sum (s:=univ) (fun i _ => norm_le_pi_norm (z-x) i)
    simpa [bandwidth,Real.norm_eq_abs] using hh
  have ha (ξ y : Coordinates n) : phase y ξ = phase ξ y := by
    unfold phase
    simp_rw [mul_comm (y _) (ξ _)]
  let L := 16*(n:ℝ)*‖z-x‖
  have hL : 0≤L := by unfold L; positivity
  have hm (ξ) : ‖fourier F ξ * phase z ξ - fourier F ξ * phase x ξ‖ ≤
      ‖fourier F ξ‖ * L := by
    by_cases hz : fourier F ξ=0
    · simp [hz]
    have hξ : ‖ξ‖≤2 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro i
      rw [Real.norm_eq_abs]
      exact (single_le_sum (fun j _ => abs_nonneg (ξ j)) (mem_univ i)).trans (hu ξ hz)
    rw [←mul_sub,norm_mul,ha ξ z,ha ξ x]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (phase_error ξ x z).trans ?_
    have hπ : 2*Real.pi*‖ξ‖≤16 := by nlinarith [Real.pi_lt_four,Real.pi_pos]
    apply (mul_le_mul hπ hw (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)).trans_eq
    unfold L
    ring
  have hfi := fourier_integrable F
  have hi (y) : Integrable (fun ξ => fourier F ξ * phase y ξ) :=
    hfi.norm.mono' (hfi.aestronglyMeasurable.mul (continuous_phase y).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by simp [phase_norm])
  rw [←fourier_recovery F z,←fourier_recovery F x,←integral_sub (hi z) (hi x)]
  apply (norm_integral_le_of_norm_le (hfi.norm.mul_const L) (ae_of_all _ hm)).trans
  rw [integral_mul_const]
  apply (mul_le_mul_of_nonneg_right (tensorB_spec F hK hf hu) hL).trans_eq
  unfold L strictLip
  push_cast
  ring

def strictCostQ (n : ℕ) (K : ℚ) := 1+(K*4^(6*n)+K)

theorem strictCostQ_one (n : ℕ) {K : ℚ} (hk : 0≤K) : 1≤(strictCostQ n K:ℝ) := by
  exact_mod_cast (show 1≤strictCostQ n K from le_add_of_nonneg_right (by positivity))

private theorem strict_local {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) {K : ℚ}
    (hK : 0≤K) (hf : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ)))
    (hs : StrictTest F) (x z : Coordinates n) {m L : ℝ}
    (hm : 0<m) (hl : 0<L)
    (hb : 3*(strictLip n K:ℝ)*m^2*(1+m)^(4*n)≤L)
    (hsmall : ‖x‖≤m) (hxz : ‖z-x‖≤3/L*‖x‖) :
    ‖F z-F x‖ ≤ (strictCostQ n K:ℝ)/m * ∏ i,polyWeight (x i) := by
  have hprod : 1/(1+m)^(4*n) ≤ ∏ i,polyWeight (x i) := by
    have h (i) : 1/(1+m)^4 ≤ polyWeight (x i) := by
      unfold polyWeight
      rw [←Real.norm_eq_abs]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (by positivity) (add_le_add_right ((norm_le_pi_norm x i).trans hsmall) 1) 4)
    have hh := prod_le_prod₀ (s:=univ) (fun _ _ => by positivity) (fun i _ => h i)
    simpa [div_pow,←pow_mul] using hh
  apply (strict_lipschitz F hK hf hs x z).trans
  apply (mul_le_mul_of_nonneg_left (hxz.trans
    (mul_le_mul_of_nonneg_left hsmall (by positivity))) (Nat.cast_nonneg _)).trans
  refine le_trans ?_ (mul_le_mul
    (div_le_div_of_nonneg_right (strictCostQ_one n hK) hm.le) hprod (by positivity)
    (div_nonneg (zero_le_one.trans (strictCostQ_one n hK)) hm.le))
  field_simp
  simpa only [mul_comm (3:ℝ) (strictLip n K:ℝ)] using hb

theorem strict_unfolding {n : ℕ} (F : SchwartzMap (Coordinates n) ℂ) {K : ℚ}
    (hK : 0≤K) (hf : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ)))
    (hs : StrictTest F) {m T : ℝ} (ht : 4*Real.pi≤T) (hm : 7≤m) (hl : m≤Real.log T)
    (hb : 3*(strictLip n K:ℝ)*m^2*(1+m)^(4*n)≤Real.log T)
    (s : ℝ) (hw : s∈Icc T (2*T)) (t : Fin n → ℝ) :
    let x : Coordinates n := fun i => physical T (t i) s
    let z : Coordinates n := fun i => phi (t i)-phi s
    ‖F z-F x‖ ≤ (strictCostQ n K:ℝ)/m * ∏ i,polyWeight (x i) := by
  intro x z
  have hp : 0<T := by linarith [Real.pi_pos]
  have hlog : 0<Real.log T := by linarith
  have hmp : 0<m := by linarith
  have hk : 0≤(K:ℝ) := by exact_mod_cast hK
  by_cases hsmall : ‖x‖<m
  · apply strict_local F hK hf hs x z hmp hlog hb hsmall.le
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hi : t i∈Icc (T/2) (3*T) := by
      have ha : |(t i-s)*Real.log T/(2*Real.pi)| < Real.log T :=
        (show |x i|≤‖x‖ by simpa using norm_le_pi_norm x i).trans_lt (hsmall.trans_le hl)
      rw [abs_div,abs_mul,abs_of_pos hlog,abs_of_pos (show 0<2*Real.pi by positivity),
        div_lt_iff₀ (by positivity),mul_comm (Real.log T),mul_lt_mul_iff_left₀ hlog] at ha
      constructor <;> linarith [(abs_lt.mp ha).1,(abs_lt.mp ha).2,hw.1,hw.2]
    have H := local_unfolding (by linarith [Real.pi_gt_three] : 2≤T) hlog hw hi
    have h3 : 1+Real.log 3≤3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
    exact H.trans (mul_le_mul (div_le_div_of_nonneg_right h3 hlog.le)
      (norm_le_pi_norm x i) (abs_nonneg _) (by positivity))
  · have hzx (j) : 1+‖x j‖≤4*(1+‖z j‖) := by
      simp only [Real.norm_eq_abs]
      have hg := global_unfolding (by linarith : 4≤Real.log T) hp hw.1 (t j)
      change |x j|/4≤|z j| at hg
      linarith
    have hz := envelope_transport x z (by norm_num : 0<(4:ℝ)) hzx
    rw [div_mul_eq_mul_div,le_div_iff₀ hmp]
    refine (mul_le_mul ((_root_.norm_sub_le _ _).trans (add_le_add (hf z) (hf x)))
      (show m≤1+‖x‖ by linarith) hmp.le (by positivity)).trans ?_
    rw [add_mul,mul_assoc,mul_assoc]
    apply (add_le_add (mul_le_mul_of_nonneg_left hz hk)
      (mul_le_mul_of_nonneg_left (coordinate_tail x) hk)).trans
    rw [←mul_assoc,←add_mul]
    unfold strictCostQ
    push_cast
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (prod_nonneg fun _ _ => polyWeight_nonneg _)

def strictScale (n : ℕ) (K B ε : ℚ) : ℕ :=
  7 + ⌈2*((K+2*strictCostQ n K)*B)/ε⌉₊

def strictExponent (n : ℕ) (K B ε : ℚ) : ℕ :=
  let m := strictScale n K B ε
  m + 3*strictLip n K*m^2*(1+m)^(4*n)

def strictDyadicFloor (n : ℕ) (K B ε : ℚ) (N : ℕ) : ℕ :=
  max N (3^strictExponent n K B ε)

theorem strict_dyadic_floor_spec {n : ℕ} (rh : RiemannHypothesis)
    (F : SchwartzMap (Coordinates n) ℂ) {K B ε : ℚ} (hK : 0≤K) (he : 0<ε)
    (hf : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ)))
    (hs : StrictTest F) (N : ℕ)
    (hb : ∀ T : ℝ,(N:ℝ)≤T → physicalMeanWeight (actual_normalizedCounting rh) n T≤(B:ℝ))
    (hp : ∀ T : ℝ,(N:ℝ)≤T → ‖physicalTest (actual_normalizedCounting rh) F T-sineTest F‖ ≤ (ε:ℝ)/2)
    {T : ℝ} (ht : (strictDyadicFloor n K B ε N:ℝ)≤T) :
    ‖dyadicAverage (signedTuple (actual_normalizedCounting rh) F) T - sineTest F‖ ≤ (ε:ℝ) := by
  let m := strictScale n K B ε
  let q := strictExponent n K B ε
  have hm : (7:ℕ)≤m := Nat.le_add_right _ _
  have hmq : m≤q := Nat.le_add_right _ _
  have htN : (N:ℝ)≤T := (Nat.cast_le.mpr (le_max_left _ _)).trans ht
  have hq : (3:ℝ)^q ≤ T := by
    refine le_trans ?_ ht
    exact_mod_cast (le_max_right N (3^q))
  have hT : (3:ℝ)^7≤T := (pow_le_pow_right₀ (by norm_num) (hm.trans hmq)).trans hq
  have ht' : 4*Real.pi≤T := by linarith [Real.pi_lt_four]
  have hlog := Real.log_le_log (by positivity : 0<(3:ℝ)^q) hq
  rw [Real.log_pow] at hlog
  have hl : 1≤Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  have hq' : (q:ℝ)≤Real.log T := (le_mul_of_one_le_right (by positivity) hl).trans hlog
  have hm' : (7:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  have hml : (m:ℝ)≤Real.log T := (Nat.cast_le.mpr hmq).trans hq'
  have hL : 3*(strictLip n K:ℝ)*(m:ℝ)^2*(1+m:ℝ)^(4*n)≤Real.log T := by
    refine le_trans ?_ hq'
    exact_mod_cast (Nat.le_add_left (3*strictLip n K*m^2*(1+m)^(4*n)) m)
  have hc := actual_dyadic_bound_at_scale rh F hK hf ht' (by linarith : 1≤(m:ℝ)) hml
    (zero_le_one.trans (strictCostQ_one n hK)) (strict_unfolding F hK hf hs ht' hm' hml hL)
    (hb T htN)
  have hceil : 2*((K+2*strictCostQ n K)*B)/ε≤(m:ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left ⌈2*((K+2*strictCostQ n K)*B)/ε⌉₊ 7))
  have hcost : ((K:ℝ)+2*(strictCostQ n K:ℝ))*(B:ℝ)/(m:ℝ) ≤ (ε:ℝ)/2 := by
    apply (div_le_iff₀ (show 0<(m:ℝ) by linarith)).mpr
    have hh : 2*(((K:ℝ)+2*(strictCostQ n K:ℝ))*(B:ℝ)) ≤ (m:ℝ)*(ε:ℝ) := by
      exact_mod_cast (div_le_iff₀ he).mp hceil
    linarith
  exact (norm_sub_le_norm_sub_add_norm_sub _ (physicalTest (actual_normalizedCounting rh) F T) _).trans
    ((add_le_add (hc.trans hcost) (hp T htN)).trans_eq (by ring))

#eval strictExponent 2 1 1 (1/10)
#check strict_dyadic_floor_spec
#print axioms strict_lipschitz
#print axioms strict_unfolding
#print axioms strict_dyadic_floor_spec
end Work2.Arithmetic.CountBridge
