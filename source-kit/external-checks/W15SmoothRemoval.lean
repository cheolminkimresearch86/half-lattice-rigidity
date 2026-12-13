module

public import W15Smooth

@[expose] public section

/-! Remove the effective cutoff at a fixed height. The main term is
centered before bounding the difference, keeping the exact missing mass. -/
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Work2.Arithmetic.EffectiveCutoff

variable {δ : ℝ} (hd : 0<δ) (hd' : δ≤1/4)

include hd hd' in
theorem edge_mass {T : ℝ} (ht : 0<T) :
    (∫ s in Ioc T (2*T),1-pulse hd (s/T)) = δ*T := by
  have hi : IntegrableOn (fun s => pulse hd (s/T)) (Ioc T (2*T)) :=
    ((pulse_smooth hd).continuous.comp (continuous_id.div_const T)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [integral_sub (integrableOn_const measure_Ioc_lt_top.ne) hi,
    setIntegral_const,Real.volume_real_Ioc_of_le (by linarith : T≤2*T),smul_eq_mul,mul_one]
  have he (s : ℝ) (hs : s∉Ioc T (2*T)) : pulse hd (s/T) = 0 :=
    Complex.ofReal_eq_zero.mp (outside hd ht hs)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero he,Measure.integral_comp_div,
    abs_of_pos ht,smul_eq_mul,pulse_mass hd hd']
  ring

private theorem edge_bound {α : ℝ} (hp : 0<α) (z v : ℂ) (u : ℝ) :
    ‖((1:ℂ)-weight hd u)*(v-z)‖ ≤
      α * ‖v‖^2 + (α⁻¹+‖z‖)*(1-pulse hd u) := by
  let r := 1-pulse hd u
  have hr : 0≤r := sub_nonneg.mpr (pulse_le_one hd u)
  have hr' : r≤1 := sub_le_self _ (pulse_nonneg hd u)
  have h : ‖v‖≤α*‖v‖^2+α⁻¹ := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add,mul_inv_cancel₀ hp.ne']
    nlinarith [sq_nonneg (α*‖v‖-1),sq_nonneg (α*‖v‖)]
  have hn : ‖(1:ℂ)-weight hd u‖ = r := by
    rw [weight,← Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_of_nonneg hr]
  rw [norm_mul,hn]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le v z) hr).trans
  change _ ≤ _ + _ * r
  nlinarith only [mul_le_mul_of_nonneg_left h hr,mul_le_mul_of_nonneg_right hr' (show 0≤α*‖v‖^2 by positivity)]

theorem centered_difference {T : ℝ} (ht : 0<T) (v : ℝ→ℂ) (z : ℂ)
    (hi : IntegrableOn v (Ioc T (2*T))) :
    (T:ℂ)⁻¹*(∫ x in Ioc T (2*T),v x)-z -
    ((T:ℂ)⁻¹*(∫ x,weight hd (x/T)*v x)-z*(∫ x,weight hd x)) =
    (T:ℂ)⁻¹*(∫ x in Ioc T (2*T), ((1:ℂ)-weight hd (x/T))*(v x-z)) := by
  let w := fun x => weight hd (x/T)
  let I := Ioc T (2*T)
  have hw : Continuous w := (smooth hd).continuous.comp (continuous_id.div_const T)
  have hiw : IntegrableOn w I := hw.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hvw : IntegrableOn (fun x => w x*v x) I :=
    IntegrableOn.continuousOn_mul_of_subset hw.continuousOn hi isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have he : (∫ x in I,w x)= (T:ℂ)*(∫ x,weight hd x) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ h => outside hd ht h)]
    rw [Measure.integral_comp_div,abs_of_pos ht,Complex.real_smul]
  have he' : (∫ x in I,w x*v x)=∫ x,w x*v x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ h => by rw [show w _ = 0 from outside hd ht h,zero_mul])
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

include hd' in
theorem cutoff_error {T B α : ℝ} (ht : 0<T) (hp : 0<α) (v : ℝ→ℂ) (z : ℂ)
    (hi : IntegrableOn v (Ioc T (2*T))) (hi' : IntegrableOn (fun s => ‖v s‖^2) (Ioc T (2*T)))
    (hb : (∫ s in Ioc T (2*T),‖v s‖^2) ≤ B*T) :
    ‖(T:ℂ)⁻¹*(∫ x in Ioc T (2*T),v x)-z -
      ((T:ℂ)⁻¹*(∫ x,weight hd (x/T)*v x)-z*(∫ x,weight hd x))‖ ≤
      α*B+(α⁻¹+‖z‖)*δ := by
  rw [centered_difference hd ht v z hi,norm_mul,norm_inv,Complex.norm_of_nonneg ht.le,inv_mul_le_iff₀ ht]
  let I := Ioc T (2*T)
  let w := fun s => 1-pulse hd (s/T)
  have hw : Continuous w := continuous_const.sub ((pulse_smooth hd).continuous.comp (continuous_id.div_const T))
  have hiw : IntegrableOn w I := hw.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF : IntegrableOn (fun s => ((1:ℂ)-weight hd (s/T))*(v s-z)) I :=
    IntegrableOn.continuousOn_mul_of_subset
      (continuous_const.sub ((smooth hd).continuous.comp (continuous_id.div_const T))).continuousOn
      (hi.sub (integrableOn_const measure_Ioc_lt_top.ne)) isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono hF.norm ((hi'.const_mul α).add (hiw.const_mul (α⁻¹+‖z‖)))
    (fun s => edge_bound hd hp z (v s) (s/T))).trans
  simp only [Pi.add_apply]
  rw [integral_add (hi'.const_mul α) (hiw.const_mul (α⁻¹+‖z‖)),integral_const_mul,integral_const_mul]
  have he : (∫ s in I,w s)≤δ*T := (edge_mass hd hd' ht).le
  exact (add_le_add (mul_le_mul_of_nonneg_left hb hp.le)
    (mul_le_mul_of_nonneg_left he (by positivity : 0≤α⁻¹+‖z‖))).trans_eq (by ring)

#print axioms edge_mass
#print axioms centered_difference
#print axioms cutoff_error
end Work2.Arithmetic.EffectiveCutoff
