module

public import Work2.W8LinearCertificateBand
public import Work2.W8FiniteVariance
public import Work2.W8EffectiveTransfer
public import Work2.W8AlignmentUpper

@[expose] public section

/-! The compactly tapered factorial tests control physical first and second
moments uniformly over all admissible point processes. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Work2.W8
open Model Band QuantWindows Quantitative Cutoffs
variable {Ω : Type*} [MeasurableSpace Ω]

theorem pair_transfer_provided {t ε C : ℝ} (ht : 0<t) (he : 0<ε) {g : Coordinates 2 → ℝ}
    (hg : Measurable g) (hC : 0≤C) (hB : ∀ x, |g x| ≤ C*∏ i,v (x i/Lscale t))
    {a : ℝ} (hWidth : |a| * taperConstant 2 (5^2) C (Lscale t) ≤ ε/3)
    (F : SchwartzMap (Coordinates 2) ℂ) (F_eq : ∀ x, F x=(g x:ℂ)*∏ i,(chi (a*x i):ℂ)) :
    ∀ (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Config), Measurable X → UnitCellL4 P X →
      factorialTestDiscrepancy P X F ≤ ε/3 →
      |(∫ x,g x ∂absoluteLaw P X 2)-∫ x,g x*sineDensity x|≤ε := by
  have hL : 0<Lscale t := by unfold Lscale;positivity
  have H := effective_taper_transfer (Ω:=Ω) (by decide) (by decide) hg hL hC he hB a hWidth
  intro P _ X hX hc hdiff
  obtain ⟨W,hW,hW₀,hw⟩ := scaled_window_envelope hL
  let D (j : Fin 2 → ℤ) := C*∏ i,W (j i)
  have hd : Summable D := (product_envelope_summable hW hW₀).mul_left C
  have hi : Integrable g (absoluteLaw P X 2) := by
    apply integrable_cube_envelope (B:=(5:ℝ)^2) (fun j=>by simpa [ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤5)] using! absolute_cube_mass (by decide : 0<2) (by decide) hX hc j) hg hd
      (fun j=>mul_nonneg hC (Finset.prod_nonneg (fun i _=>hW₀ _)))
    intro j x hx
    exact (hB x).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _=>v_nonneg _)
      (fun i _=>(le_abs_self _).trans (hw _ _ (hx i)))) hC)
  apply H P X hX hc
  rwa [taperedDiscrepancy_eq_test (a:=a) hX hi F (fun x=>by simpa only [coordinateTaper,Complex.ofReal_mul,Complex.ofReal_prod] using! F_eq x)]

theorem finite_pair_transfer {t ε C : ℝ} (ht : 0<t) (he : 0<ε) {g : Coordinates 2 → ℝ}
    (hg : Measurable g) (hC : 0≤C) (hB : ∀ x, |g x| ≤ C*∏ i,v (x i/Lscale t))
    (hS : ∀ a, 0<a → a≤t/2 → ∃ F : SchwartzMap (Coordinates 2) ℂ, StrictTest F ∧
      ∀ x, F x=(g x:ℂ)*∏ i,(chi (a*x i):ℂ)) :
    ∃ F : SchwartzMap (Coordinates 2) ℂ, StrictTest F ∧
      ∀ (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Config), Measurable X → UnitCellL4 P X →
      factorialTestDiscrepancy P X F ≤ ε/3 →
      |(∫ x,g x ∂absoluteLaw P X 2)-∫ x,g x*sineDensity x|≤ε := by
  have hL : 0<Lscale t := by unfold Lscale;positivity
  let K := taperConstant 2 (5^2) C (Lscale t)
  let Z := max 1 K
  let a := min (t/2) ((ε/3)/Z)
  have hZ : 0<Z := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ha : 0<a := lt_min (by positivity) (div_pos (by positivity) hZ)
  have ha' : a≤t/2 := min_le_left _ _
  have hz : |a| * K≤ε/3 := by
    rw [abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) ha.le).trans ((le_div_iff₀ hZ).mp (min_le_right _ _))
  obtain ⟨F,hF,F_eq⟩ := hS a ha ha'
  exact ⟨F,hF,pair_transfer_provided ht he hg hC hB hz F F_eq⟩

theorem windowCount_mean {P : Measure Ω} {X : Ω→Config} (hX : Measurable X) (hs : Stationary P X)
    (hm : LocalMoment P X 1) {L : ℝ} (hL : 0<L) :
    Integrable (fun z => windowCount (X z) L) P ∧ (∫ z,windowCount (X z) L ∂P)=(processIntensity P X).toReal := by
  have E := linear_statistic_campbell hX hs hm (density_integrable hL)
  simp only [count_sum,density_mass hL,smul_eq_mul,mul_one] at E
  exact E

private theorem markDiff_bound {t : ℝ} (ht : 0<t) (hu : t≤1/16) (u : ℝ) :
    |markDiff t ht u|≤2 := by
  have he := (Complex.abs_re_le_norm _).trans (edge_inner_envelopes ht (by linarith) u).1
  have henv : envelope t u≤1 := by
    unfold envelope;split
    · rfl
    · exact (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans (min_le_left _ _)
  exact (abs_sub _ _).trans (add_le_add (he.trans henv) (inner_mark_le_one ht (by linarith) _ ) |>.trans_eq (by norm_num))

theorem mark_pair_envelope {t : ℝ} (ht : 0<t) (hu : t≤1/16) :
    let L := Lscale t
    let g := pairKernel (markDiff t ht) L
    Measurable g ∧ ∀ x, |g x|≤2*∏ i,v (x i/L) := by
  let L := Lscale t
  let f := markDiff t ht
  let g := pairKernel f L
  have hL : 0<L := by dsimp [L,Lscale];positivity
  have h1 : 1≤L := ((one_le_div₀ ht).2 (by linarith : t≤10^4)).trans (Lscale_lower ht (by linarith))
  have mf : Measurable f := (edgePolynomial_continuous ht).measurable.sub (innerPolynomial_continuous ht).measurable
  have mp (i : Fin 2) : Measurable (fun x : Coordinates 2 => x i) := measurable_pi_apply i
  have mv (i : Fin 2) : Measurable (fun x : Coordinates 2 => v (x i/L)) := v_continuous.measurable.comp ((mp i).div_const L)
  have mg : Measurable g := ((mv 0).mul (mv 1)).mul (mf.comp ((mp 1).sub (mp 0)))
  have b (x : Coordinates 2) : |g x|≤2*∏ i,v (x i/L) := by
    change |v (x 0/L)*v (x 1/L)*f (x 1-x 0)|≤_
    rw [abs_mul,abs_of_nonneg (mul_nonneg (v_nonneg _) (v_nonneg _)),Fin.prod_univ_two,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (markDiff_bound ht hu _) (mul_nonneg (v_nonneg _) (v_nonneg _))
  exact ⟨mg,b⟩

theorem difference_mean_from_integral {t : ℝ} (ht : 0<t) (hu : t≤1/16)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω→Config} (hX : Measurable X) (hs : Stationary P X)
    (hm : LocalMoment P X 1) (hc : UnitCellL4 P X) (hi : |(processIntensity P X).toReal-1|≤t/100)
    (h : let g := pairKernel (markDiff t ht) (Lscale t)
         |(∫ x,g x ∂absoluteLaw P X 2)-∫ x,g x*sineDensity x|≤(Lscale t)*t/8) :
    (∫ z,ordinaryPair (X z) (Lscale t) (markDiff t ht) ∂P) ≤ 4*t+t/4 := by
  let L := Lscale t
  let f := markDiff t ht
  let g := pairKernel f L
  have hL : 0<L := by dsimp [L,Lscale];positivity
  have h1 : 1≤L := ((one_le_div₀ ht).2 (by linarith : t≤10^4)).trans (Lscale_lower ht (by linarith))
  have mf : Measurable f := (edgePolynomial_continuous ht).measurable.sub (innerPolynomial_continuous ht).measurable
  change |(∫ x,g x ∂absoluteLaw P X 2)-∫ x,g x*sineDensity x|≤L*t/8 at h
  have hG := weighted_L1 (f:=fun u=>f u/2) (mf.div_const 2) (fun u => by
    rw [abs_div];norm_num;linarith [markDiff_bound ht hu u]) hX hc hL
  have hgi : Integrable g (absoluteLaw P X 2) := by
    convert! hG.1.const_mul 2 using 1
    funext x;dsimp [g,pairKernel,weightedEdge];ring
  have hmean := labelTest_L1 hX hgi
  have hl : Integrable (fun z=>weightedPair (X z) L f) P := hmean.1.div_const L
  have he : (∫ z,weightedPair (X z) L f ∂P)=(∫ x,g x ∂absoluteLaw P X 2)/L := by
    unfold weightedPair
    rw [integral_div]
    exact congrArg (fun y:ℝ=>y/L) hmean.2
  have hd := windowCount_mean hX hs hm hL
  change (∫ z,weightedPair (X z) L f+f 0*windowCount (X z) L ∂P)≤_
  rw [integral_add hl (hd.1.const_mul _),integral_const_mul,hd.2,he]
  have hreference := difference_reference_mean ht hu h1
  change refMean v f L+f 0≤_ at hreference
  have hp := div_le_div_of_nonneg_right (abs_le.mp h).2 hL.le
  rw [sub_div,show (L*t/8)/L=t/8 by field_simp <;> ring] at hp
  change (∫ x,g x ∂absoluteLaw P X 2)/L-refMean v f L≤_ at hp
  have herr : f 0*((processIntensity P X).toReal-1) ≤ 2*(t/100) := le_trans (le_abs_self (f 0*((processIntensity P X).toReal-1))) (by
    rw [abs_mul];exact mul_le_mul (markDiff_bound ht hu _) hi (abs_nonneg _) (by norm_num))
  nlinarith

theorem finite_difference_mean {t : ℝ} (ht : 0<t) (hu : t≤1/16) :
    ∃ F : SchwartzMap (Coordinates 2) ℂ, StrictTest F ∧
      ∀ (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω→Config), Measurable X → Stationary P X → LocalMoment P X 1 →
      UnitCellL4 P X → |(processIntensity P X).toReal-1| ≤ t/100 →
      factorialTestDiscrepancy P X F ≤ (Lscale t*t/8)/3 →
      (∫ z,ordinaryPair (X z) (Lscale t) (markDiff t ht) ∂P) ≤ 4*t+t/4 := by
  let L := Lscale t
  let f := markDiff t ht
  let g := pairKernel f L
  have hL : 0<L := by dsimp [L,Lscale];positivity
  have h1 : 1≤L := ((one_le_div₀ ht).2 (by linarith : t≤10^4)).trans (Lscale_lower ht (by linarith))
  have mf : Measurable f := (edgePolynomial_continuous ht).measurable.sub (innerPolynomial_continuous ht).measurable
  obtain ⟨mg,b⟩ := mark_pair_envelope ht hu
  obtain ⟨F,hF,H⟩ := finite_pair_transfer (Ω:=Ω) ht (by positivity : 0<L*t/8) mg (by norm_num) b (fun _=>strict_difference_pair ht hu)
  refine ⟨F,hF,?_⟩
  intro P _ X hX hs hm hc hi htest
  have h := H P X hX hc htest
  exact difference_mean_from_integral ht hu hX hs hm hc hi h

theorem difference_mean_of_matches {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω→Config} (hX : Measurable X)
    (hs : Stationary P X) (hm : LocalMoment P X 1) (hc : UnitCellL4 P X) (hi : UnitIntensity P X)
    (h₂ : Matches P X 2) {t : ℝ} (ht : 0<t) (hu : t≤1/16) :
    (∫ z,ordinaryPair (X z) (Lscale t) (markDiff t ht) ∂P) ≤ 4*t+t/4 := by
  obtain ⟨F,hF,H⟩ := finite_difference_mean (Ω:=Ω) ht hu
  apply H P X hX hs hm hc
  · rw [processIntensity_eq_one hX hi];simp;positivity
  · unfold factorialTestDiscrepancy;rw [h₂ _ hF,sub_self,norm_zero];unfold Lscale;positivity

#print axioms finite_pair_transfer
#print axioms finite_difference_mean
#print axioms difference_mean_of_matches
end Work2.W8
