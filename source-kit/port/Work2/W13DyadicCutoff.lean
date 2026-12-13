module

public import Work2.W13PhysicalPrime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-! A smooth inner height window on [1,2] and an explicit L² estimate for
removal of its two boundary strips. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Work2.Arithmetic.DyadicCutoff

variable {δ : ℝ} (hd : 0<δ) (hd' : δ<1/2)

def bump : ContDiffBump (3/2:ℝ) := ⟨1/2-δ,1/2,by linarith,by linarith⟩

def weight (x : ℝ) : ℂ := (bump hd hd' x:ℝ)

theorem smooth : ContDiff ℝ ∞ (weight hd hd') :=
  Complex.ofRealCLM.contDiff.comp (bump hd hd').contDiff

theorem compact : HasCompactSupport (weight hd hd') :=
  (bump hd hd').hasCompactSupport.comp_left Complex.ofReal_zero

theorem supported : tsupport (weight hd hd') ⊆ Icc (1:ℝ) 2 := by
  refine (tsupport_comp_subset (g:=Complex.ofReal) Complex.ofReal_zero (bump hd hd')).trans ?_
  rw [ContDiffBump.tsupport_eq, Real.closedBall_eq_Icc]
  change Icc (3/2-1/2:ℝ) (3/2+1/2) ⊆ _
  norm_num

theorem outside {T s : ℝ} (ht : 0<T) (hs : s∉Ioc T (2*T)) :
    weight hd hd' (s/T)=0 := by
  unfold weight
  rw [Complex.ofReal_eq_zero]
  apply ContDiffBump.zero_of_le_dist
  rw [Real.dist_eq]
  change 1/2 ≤ |s/T-3/2|
  by_contra! hh
  obtain ⟨hl,hu⟩ := abs_lt.mp hh
  apply hs
  refine ⟨?_, ((div_lt_iff₀ ht).mp (show s/T<2 by linarith)).le⟩
  have h := (lt_div_iff₀ ht).mp (show 1<s/T by linarith)
  simpa using h

theorem edge_mass {T : ℝ} (ht : 0<T) :
    (∫ s in Ioc T (2*T),1-bump hd hd' (s/T)) ≤ (2*δ)*T := by
  let a := (1+δ)*T
  let b := (2-δ)*T
  have ha : T ≤ a := by unfold a; nlinarith
  have hb : b ≤ 2*T := by unfold b; nlinarith
  have hab : a≤b := mul_le_mul_of_nonneg_right (by linarith : 1+δ≤2-δ) ht.le
  let f := fun s => bump hd hd' (s/T)
  have hi : IntegrableOn f (Ioc T (2*T)) :=
    ((bump hd hd').continuous.comp (continuous_id.div_const T)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hlow : b-a ≤ ∫ s in Ioc T (2*T),f s := by
    have hsub : Ioc a b ⊆ Ioc T (2*T) := Ioc_subset_Ioc ha hb
    have he : (∫ s in Ioc a b,f s) = ∫ _s in Ioc a b,(1:ℝ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
      apply ContDiffBump.one_of_mem_closedBall
      rw [Metric.mem_closedBall,Real.dist_eq]
      have hl : 1+δ≤s/T := (le_div_iff₀ ht).mpr hs.1.le
      have hu : s/T≤2-δ := (div_le_iff₀ ht).mpr hs.2
      exact abs_le.mpr (show -(1/2-δ)≤s/T-3/2 ∧ s/T-3/2≤1/2-δ by constructor <;> linarith)
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hab,smul_eq_mul,mul_one] at he
    exact he.symm.le.trans (setIntegral_mono_set hi (ae_of_all _ fun _ => (bump hd hd').nonneg)
      (Eventually.of_forall hsub))
  change (∫ s in Ioc T (2*T),(1:ℝ)-f s) ≤ _
  rw [integral_sub (integrableOn_const measure_Ioc_lt_top.ne) hi,setIntegral_const,
    Real.volume_real_Ioc_of_le (by linarith : T≤2*T), smul_eq_mul,mul_one]
  unfold a b at hlow
  linarith

private theorem edge_bound {α : ℝ} (hp : 0<α) (z v : ℂ) (u : ℝ) :
    ‖((1:ℂ)-weight hd hd' u)*(v-z)‖ ≤
      α * ‖v‖^2 + (α⁻¹+‖z‖)*(1-bump hd hd' u) := by
  let r := 1-bump hd hd' u
  have hr : 0≤r := sub_nonneg.mpr (bump hd hd').le_one
  have hr' : r≤1 := sub_le_self _ (bump hd hd').nonneg
  have h : ‖v‖≤α*‖v‖^2+α⁻¹ := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add,mul_inv_cancel₀ hp.ne']
    nlinarith [sq_nonneg (α*‖v‖-1),sq_nonneg (α*‖v‖)]
  have hn : ‖(1:ℂ)-weight hd hd' u‖ = r := by
    rw [weight,← Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_of_nonneg hr]
  rw [norm_mul,hn]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le v z) hr).trans
  change _ ≤ _ + _ * r
  nlinarith only [mul_le_mul_of_nonneg_left h hr,mul_le_mul_of_nonneg_right hr' (show 0≤α*‖v‖^2 by positivity)]

theorem centered_difference {T : ℝ} (ht : 0<T) (v : ℝ→ℂ) (z : ℂ)
    (hi : IntegrableOn v (Ioc T (2*T))) :
    (T:ℂ)⁻¹*(∫ x in Ioc T (2*T),v x)-z -
    ((T:ℂ)⁻¹*(∫ x,weight hd hd' (x/T)*v x)-z*(∫ x,weight hd hd' x)) =
    (T:ℂ)⁻¹*(∫ x in Ioc T (2*T), ((1:ℂ)-weight hd hd' (x/T))*(v x-z)) := by
  let w := fun x => weight hd hd' (x/T)
  let I := Ioc T (2*T)
  have hw : Continuous w := (smooth hd hd').continuous.comp (continuous_id.div_const T)
  have hiw : IntegrableOn w I := hw.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hvw : IntegrableOn (fun x => w x*v x) I :=
    IntegrableOn.continuousOn_mul_of_subset hw.continuousOn hi isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have he : (∫ x in I,w x)= (T:ℂ)*(∫ x,weight hd hd' x) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ h => outside hd hd' ht h)]
    rw [Measure.integral_comp_div,abs_of_pos ht,Complex.real_smul]
  have he' : (∫ x in I,w x*v x)=∫ x,w x*v x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ h => by rw [show w _ = 0 from outside hd hd' ht h,zero_mul])
  have ht' : (T:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hi' : IntegrableOn (fun x => v x-z) I := hi.sub (integrableOn_const measure_Ioc_lt_top.ne)
  have hp (x : ℝ) : ((1:ℂ)-w x)*(v x-z) = (v x-z)-(w x*v x-w x*z) := by ring
  change _ - ((T:ℂ)⁻¹*(∫ x,w x*v x)-_) = (T:ℂ)⁻¹*(∫ x in I,((1:ℂ)-w x)*(v x-z))
  simp_rw [hp]
  have hvz : IntegrableOn (fun x => w x*v x-w x*z) I := hvw.sub (hiw.mul_const z)
  rw [integral_sub hi' hvz,
    integral_sub hi (integrableOn_const measure_Ioc_lt_top.ne),
    integral_sub hvw (hiw.mul_const z),integral_mul_const,he,he',setIntegral_const]
  rw [Real.volume_real_Ioc_of_le (by linarith : T≤2*T),Complex.real_smul]
  push_cast
  field_simp
  ring

theorem cutoff_error {T B α : ℝ} (ht : 0<T) (hp : 0<α) (v : ℝ→ℂ) (z : ℂ)
    (hi : IntegrableOn v (Ioc T (2*T))) (hi' : IntegrableOn (fun s => ‖v s‖^2) (Ioc T (2*T)))
    (hb : (∫ s in Ioc T (2*T),‖v s‖^2) ≤ B*T) :
    ‖(T:ℂ)⁻¹*(∫ x in Ioc T (2*T),v x)-z -
      ((T:ℂ)⁻¹*(∫ x,weight hd hd' (x/T)*v x)-z*(∫ x,weight hd hd' x))‖ ≤
      α*B+(α⁻¹+‖z‖)*(2*δ) := by
  rw [centered_difference hd hd' ht v z hi,norm_mul,norm_inv,Complex.norm_of_nonneg ht.le,inv_mul_le_iff₀ ht]
  let I := Ioc T (2*T)
  let w := fun s => 1-bump hd hd' (s/T)
  have hw : Continuous w := continuous_const.sub ((bump hd hd').continuous.comp (continuous_id.div_const T))
  have hiw : IntegrableOn w I := hw.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF : IntegrableOn (fun s => ((1:ℂ)-weight hd hd' (s/T))*(v s-z)) I :=
    IntegrableOn.continuousOn_mul_of_subset
      (continuous_const.sub ((smooth hd hd').continuous.comp (continuous_id.div_const T))).continuousOn
      (hi.sub (integrableOn_const measure_Ioc_lt_top.ne)) isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono hF.norm ((hi'.const_mul α).add (hiw.const_mul (α⁻¹+‖z‖)))
    (fun s => edge_bound hd hd' hp z (v s) (s/T))).trans
  simp only [Pi.add_apply]
  rw [integral_add (hi'.const_mul α) (hiw.const_mul (α⁻¹+‖z‖)),integral_const_mul,integral_const_mul]
  have he : (∫ s in I,w s)≤(2*δ)*T := edge_mass hd hd' ht
  exact (add_le_add (mul_le_mul_of_nonneg_left hb hp.le)
    (mul_le_mul_of_nonneg_left he (by positivity : 0≤α⁻¹+‖z‖))).trans_eq (by ring)

theorem remove_dyadic_weight (P : ℝ → ℝ → ℂ) (z : ℂ)
    (hi : ∀ T : ℝ,1<T → IntegrableOn (P T) (Ioc T (2*T)))
    (h2 : ∃ B : ℝ,0≤B ∧ ∀ᶠ T : ℝ in atTop,
      IntegrableOn (fun s => ‖P T s‖^2) (Ioc T (2*T)) ∧
      (∫ s in Ioc T (2*T),‖P T s‖^2) ≤ B*T)
    (hsm : ∀ w : ℝ → ℂ, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ Icc 1 2 →
      Tendsto (fun T : ℝ => (T:ℂ)⁻¹ * (∫ s,w (s/T) * P T s))
        atTop (𝓝 (z * (∫ s,w s)))) :
    Tendsto (fun T : ℝ => (T:ℂ)⁻¹ * (∫ x in Ioc T (2*T),P T x)) atTop (𝓝 z) := by
  obtain ⟨B,hB,hM⟩ := h2
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let α := ε/(4*(B+1))
  have hpa : 0<α := by unfold α; positivity
  have ha : α*B ≤ ε/4 := by
    have hh : α*(4*(B+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  let C := α⁻¹ + ‖z‖
  have hC : 0<C := by unfold C; positivity
  let δ := min (1/4) (ε/(8*C))
  have hd : 0<δ := by unfold δ; positivity
  have hd' : δ<1/2 := (min_le_left _ _).trans_lt (by norm_num)
  have hc : C*(2*δ) ≤ ε/4 := by
    have hx := (le_div_iff₀ (show 0<8*C by positivity)).mp
      (show δ ≤ ε/(8*C) from min_le_right _ _)
    linarith
  have hs := hsm _ (smooth hd hd') (compact hd hd') (supported hd hd')
  filter_upwards [(Metric.tendsto_nhds.mp hs) (ε/2) (by positivity),
    eventually_gt_atTop (1:ℝ),hM] with T hclose ht hm
  rw [dist_eq_norm] at hclose ⊢
  have hb := cutoff_error hd hd' (zero_lt_one.trans ht) hpa (P T) z (hi T ht) hm.1 hm.2
  let y := (T:ℂ)⁻¹ * (∫ s,weight hd hd' (s/T) * P T s) - z * (∫ s,weight hd hd' s)
  let x := (T:ℂ)⁻¹ * (∫ s in Ioc T (2*T),P T s) - z
  calc
    ‖x‖ = ‖x-y+y‖ := by rw [sub_add_cancel]
    _ ≤ ‖x-y‖ + ‖y‖ := norm_add_le _ _
    _ < ε := by
      have hu : ‖x-y‖ ≤ α*B+C*(2*δ) := hb
      have hv : ‖y‖ < ε/2 := hclose
      linarith only [hu,hv,ha,hc]

#print axioms remove_dyadic_weight
end Work2.Arithmetic.DyadicCutoff
