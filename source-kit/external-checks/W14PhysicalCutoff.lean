module

public import W14Unfolding

meta import W14Unfolding

@[expose] public section

/-! An executable bound for change of coordinates and cumulative averaging,
with the order-six envelopes and physical estimates as numerical inputs.
The estimates are uniform after the supplied physical starting height. -/
open Set Filter MeasureTheory Finset
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W10 Work2.Model

theorem actual_unfolding_tuple_at_scale {n : ℕ} (rh : RiemannHypothesis) (F : SchwartzMap (Coordinates n) ℂ)
    {K : ℚ} (hK : 0≤K)
    (hf : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ)))
    {C : ℝ} (hC : 0≤C)
    {T s : ℝ} (hlog : 0<Real.log T)
    (hfun : ∀ t : Fin n → ℝ,
      let x : Coordinates n := fun i => physical T (t i) s
      let z : Coordinates n := fun i => phi (t i)-phi s
      ‖F z-F x‖ ≤ C * ∏ i,polyWeight (x i)) :
    let h := actual_normalizedCounting rh
    ‖signedTuple h F (phi s)-physicalTuple h F T s‖ ≤ C * physicalWeight h n T s := by
  intro h
  have hk : 0≤(K:ℝ) := by exact_mod_cast hK
  have hf' (x) := (hf x).trans (mul_le_mul_of_nonneg_left (sixth_fourth x) hk)
  let x := linearLocation h T s
  let z := fun p => fullSignedLocation h p-phi s
  let w := fun p => polyWeight (x p)
  let E : (Fin n↪FullSigned)→(Fin n→FullSigned) := DFunLike.coe
  have hi : Function.Injective E := DFunLike.coe_injective
  let R := fun q : Fin n→FullSigned => C * ∏ i,w (q i)
  let G := fun l : Fin n↪FullSigned => F (z ∘ E l)-F (x ∘ E l)
  have hG (l) : ‖G l‖ ≤ R (E l) := by
    simpa only [G,z,x,E,Function.comp_def,R,w,fullSignedLocation_eq,linearLocation]
      using hfun (fun i => fullSignedHeight h (l i))
  have hw := physical_weight_summable h hlog s
  have hp := (tuple_product_sum w hw (fun _ => polyWeight_nonneg _) n).mul_left C
  have hb := hp.summable.comp_injective hi
  have hgn := Summable.of_nonneg_of_le (fun l => norm_nonneg (G l)) hG hb
  have hz := ((polynomial_compact_budget h |phi s| (abs_nonneg _)).choose_spec _ le_rfl).1
  unfold signedTuple physicalTuple tupleSum
  rw [← ((all_tuple_bound _ F hk hf' hz).1.tsum_sub (all_tuple_bound _ F hk hf' hw).1)]
  refine (norm_tsum_le_tsum_norm hgn).trans ((hgn.tsum_le_tsum hG hb).trans ?_)
  change _ ≤ C*(∑' p,w p)^n
  rw [←hp.tsum_eq]
  exact Summable.tsum_le_tsum_of_inj E hi (fun q _ => mul_nonneg hC
    (prod_nonneg fun _ _ => polyWeight_nonneg _)) (fun _ => le_rfl) hb hp.summable

theorem actual_unfolding_tuple {n : ℕ} (rh : RiemannHypothesis) (F : SchwartzMap (Coordinates n) ℂ)
    {K D : ℚ} (hK : 0≤K) (hD : 0≤D)
    (hf : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ)))
    (hd : ∀ x, ‖fderiv ℝ F x‖ ≤ (D:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ)))
    {T s : ℝ} (hT : 4*Real.pi≤T) (hl : 7≤Real.log T) (hs : s∈Icc T (2*T)) :
    let h := actual_normalizedCounting rh
    ‖signedTuple h F (phi s)-physicalTuple h F T s‖ ≤
      (unfoldingQ n K D:ℝ)/Real.log T * physicalWeight h n T s := by
  have hlog : 0<Real.log T := by linarith
  exact actual_unfolding_tuple_at_scale rh F hK hf
    (div_nonneg (by exact_mod_cast unfoldingQ_nonneg n hK hD) hlog.le) hlog
    (fun t => nonlinear_unfolding_bound F hK hD hf hd T s t hT hl hs)

def dyadicCostQ (n : ℕ) (K D B : ℚ) : ℚ := (K+2*unfoldingQ n K D)*B

theorem actual_dyadic_bound_at_scale {n : ℕ} (rh : RiemannHypothesis) (F : SchwartzMap (Coordinates n) ℂ)
    {K B : ℚ} (hK : 0≤K)
    (hf : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ)))
    {T m C : ℝ} (hT : 4*Real.pi≤T) (hm : 1≤m) (hl : m≤Real.log T) (hC : 0≤C)
    (hfun : ∀ s∈Icc T (2*T), ∀ t : Fin n → ℝ,
      let x : Coordinates n := fun i => physical T (t i) s
      let z : Coordinates n := fun i => phi (t i)-phi s
      ‖F z-F x‖ ≤ C/m * ∏ i,polyWeight (x i))
    (hb : physicalMeanWeight (actual_normalizedCounting rh) n T≤(B:ℝ)) :
    let h := actual_normalizedCounting rh
    ‖dyadicAverage (signedTuple h F) T - physicalTest h F T‖ ≤
      ((K:ℝ)+2*C)*(B:ℝ)/m := by
  intro h
  have ht : 1<T := by linarith [Real.pi_gt_three]
  have hp := zero_lt_one.trans ht
  have hlog : 0<Real.log T := by linarith
  have hk : 0≤(K:ℝ) := by exact_mod_cast hK
  have hmp := zero_lt_one.trans_le hm
  have hc : C/m≤C := div_le_self hC hm
  let I := Ioc T (2*T)
  let W := physicalWeight h n T
  let P := physicalTuple h F T
  let Z := fun s => signedTuple h F (phi s)
  have hi := physical_integrable h F ht
  have hZ : IntegrableOn Z I := dyadic_signed_height_integrable _ (actual_signedCellGrowth rh) F ht.le
  have hE (s) (hs : s∈I) : ‖Z s-P s‖ ≤ C/m * W s :=
    actual_unfolding_tuple_at_scale rh F hK hf (by positivity) hlog (hfun s ⟨hs.1.le,hs.2⟩)
  have hR (s) (hs : s∈I) : ‖Z s‖≤((K:ℝ)+C)*W s := by
    have hw : 0≤W s := pow_nonneg (tsum_nonneg fun _ => polyWeight_nonneg _) n
    have hz : ‖P s‖≤(K:ℝ)*W s := (all_tuple_bound _ F hk
      (fun x => (hf x).trans (mul_le_mul_of_nonneg_left (sixth_fourth x) hk))
      (physical_weight_summable h hlog s)).2
    rw [add_mul,add_comm]
    exact (norm_le_norm_sub_add (Z s) (P s)).trans
      (add_le_add ((hE s hs).trans (mul_le_mul_of_nonneg_right hc hw)) hz)
  have mean {f : ℝ→ℂ} {c : ℝ} (hi' : IntegrableOn f I) (hc : 0≤c)
      (hle : ∀ s∈I, ‖f s‖≤c*W s) : (∫ s in I,‖f s‖)/T ≤ c*(B:ℝ) := by
    have hh := integral_mono_ae hi'.norm (hi.2.const_mul c)
      ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono hle)
    rw [integral_const_mul] at hh
    refine (div_le_div_of_nonneg_right hh hp.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hb hc
  let Zbar := (∫ s in I,Z s)/(T:ℂ)
  have h1 : ‖dyadicAverage (signedTuple h F) T-Zbar‖≤((K:ℝ)+C)*(B:ℝ)/m :=
    (dyadic_signed_height_error _ (actual_signedCellGrowth rh) F ht).trans
      ((div_le_div_of_nonneg_left (div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) hp.le) hmp hl).trans (div_le_div_of_nonneg_right (mean hZ (by positivity) hR) hmp.le))
  have h2 : ‖Zbar - physicalTest h F T‖ ≤ C/m*(B:ℝ) := by
    change ‖(∫ s in I,Z s)/(T:ℂ)-(∫ s in I,P s)/(T:ℂ)‖≤_
    rw [←sub_div,←integral_sub hZ hi.1,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact (div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) hp.le).trans
      (mean (hZ.sub hi.1) (by positivity) hE)
  refine (norm_sub_le_norm_sub_add_norm_sub _ Zbar _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

theorem actual_dyadic_bound {n : ℕ} (rh : RiemannHypothesis) (F : SchwartzMap (Coordinates n) ℂ)
    {K D B : ℚ} (hK : 0≤K) (hD : 0≤D)
    (hf : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ)))
    (hd : ∀ x, ‖fderiv ℝ F x‖ ≤ (D:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ)))
    {T : ℝ} (hT : 4*Real.pi≤T) (hl : 7≤Real.log T)
    (hb : physicalMeanWeight (actual_normalizedCounting rh) n T≤(B:ℝ)) :
    let h := actual_normalizedCounting rh
    ‖dyadicAverage (signedTuple h F) T - physicalTest h F T‖ ≤
      (dyadicCostQ n K D B:ℝ)/Real.log T := by
  unfold dyadicCostQ
  push_cast
  exact actual_dyadic_bound_at_scale rh F hK hf hT (by linarith : 1 ≤ Real.log T) le_rfl
    (by exact_mod_cast unfoldingQ_nonneg n hK hD)
    (fun s hs t => nonlinear_unfolding_bound F hK hD hf hd T s t hT hl hs) hb

#print axioms actual_unfolding_tuple
#print axioms actual_dyadic_bound
/-- The input N is the larger of two physical thresholds, for the envelope
moment bound B and the physical-test error ε/4. -/
def physicalDyadicFloor (n : ℕ) (K D B ε : ℚ) (N : ℕ) : ℕ :=
  max N (3 ^ (7 + ⌈4*dyadicCostQ n K D B/ε⌉₊))

def physicalSignedFloor (n : ℕ) (K D B ε : ℚ) (N : ℕ) : ℕ :=
  cumulativeSignedFloor n K ε (physicalDyadicFloor n K D B ε N)

private theorem physical_log_cut {n N : ℕ} {K D B ε : ℚ} (he : 0<ε)
    {T : ℝ} (ht : (physicalDyadicFloor n K D B ε N:ℝ)≤T) :
    (N:ℝ)≤T ∧ 4*Real.pi≤T ∧ 7≤Real.log T ∧
      (dyadicCostQ n K D B:ℝ)/Real.log T ≤ (ε:ℝ)/4 := by
  let C := dyadicCostQ n K D B
  let m := ⌈4*C/ε⌉₊
  have h7 : (3:ℝ)^(7+m)≤T := by
    refine le_trans ?_ ht
    exact_mod_cast (le_max_right N (3^(7+m)))
  have hT : (3:ℝ)^7≤T := (pow_le_pow_right₀ (by norm_num) (by omega : 7≤7+m)).trans h7
  have hlog := Real.log_le_log (by positivity : 0<(3:ℝ)^(7+m)) h7
  have hl : 1≤Real.log 3 := by
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  rw [Real.log_pow,Nat.cast_add,Nat.cast_ofNat] at hlog
  have hl' : 7+(m:ℝ) ≤ Real.log T :=
    (le_mul_of_one_le_right (by positivity) hl).trans hlog
  have hm : 4*(C:ℝ)/(ε:ℝ)≤(m:ℝ) := by exact_mod_cast (Nat.le_ceil (4*C/ε))
  have he' : 0<(ε:ℝ) := by exact_mod_cast he
  refine ⟨le_trans ?_ ht,by linarith [Real.pi_lt_four],by linarith [Nat.cast_nonneg (α:=ℝ) m],?_⟩
  · exact Nat.cast_le.mpr (le_max_left _ _)
  · apply (div_le_iff₀ (show 0<Real.log T by linarith [Nat.cast_nonneg (α:=ℝ) m])).mpr
    change (C:ℝ) ≤ _
    linarith [(div_le_iff₀ he').mp (hm.trans (by linarith : (m:ℝ)≤Real.log T))]

theorem physical_signed_floor_spec {n : ℕ} (rh : RiemannHypothesis)
    (F : SchwartzMap (Coordinates n) ℂ) {K D B ε : ℚ} (hK : 0≤K) (hD : 0≤D) (he : 0<ε)
    (hf : ∀ x, ‖F x‖ ≤ (K:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ)))
    (hd : ∀ x, ‖fderiv ℝ F x‖ ≤ (D:ℝ)*∏ i,(1+‖x i‖)^(-(6:ℝ)))
    (N : ℕ)
    (hb : ∀ T : ℝ,(N:ℝ)≤T → physicalMeanWeight (actual_normalizedCounting rh) n T≤(B:ℝ))
    (hp : ∀ T : ℝ,(N:ℝ)≤T → ‖physicalTest (actual_normalizedCounting rh) F T-sineTest F‖ ≤ (ε:ℝ)/4)
    {V : ℝ} (hV : (physicalSignedFloor n K D B ε N:ℝ)≤V) :
    ‖signedTest (actual_normalizedCounting rh) F V - sineTest F‖ ≤ (ε:ℝ) := by
  have hk : 0≤(K:ℝ) := by exact_mod_cast hK
  apply cumulative_signed_floor_spec rh F hK he
    (fun x => (hf x).trans (mul_le_mul_of_nonneg_left (sixth_fourth x) hk))
    (physicalDyadicFloor n K D B ε N) _ hV
  intro T hT
  obtain ⟨ht,ht',hl,hu⟩ := physical_log_cut he hT
  have hh := (actual_dyadic_bound rh F hK hD hf hd ht' hl (hb T ht)).trans hu
  exact (norm_sub_le_norm_sub_add_norm_sub _ (physicalTest (actual_normalizedCounting rh) F T) _).trans
    ((add_le_add hh (hp T ht)).trans_eq (by ring))

#eval physicalSignedFloor 2 1 1 1 100000000 100
#check physical_signed_floor_spec
#print axioms physical_signed_floor_spec
end Work2.Arithmetic.CountBridge
