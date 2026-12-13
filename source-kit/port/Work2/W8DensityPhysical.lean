module

public import Work2.W8AlignmentUpper
public import Work2.W8LinearCertificateBand
public import Work2.W8DensityReference

@[expose] public section

/-! The ordinary configurationwise density square separates the very same
occurrence, including its intensity, from the two-distinct-label integral. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Work2.W8
open Model Band QuantWindows Quantitative
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω→Config}

theorem density_pair_meas (L : ℝ) : Measurable (densityPair L) := by
  have mp (i : Fin 2) : Measurable (fun x : Coordinates 2 => x i) := measurable_pi_apply i
  have mv (i : Fin 2) : Measurable (fun x : Coordinates 2 => w (x i/L)) := w_continuous.measurable.comp ((mp i).div_const L)
  exact (mv 0).mul (mv 1)


theorem density_pair_bound (L : ℝ) (x : Coordinates 2) : |densityPair L x|≤∏ i,v (x i/L) := by
  rw [densityPair,abs_of_nonneg (mul_nonneg (w_nonneg _) (w_nonneg _)),Fin.prod_univ_two]
  exact mul_le_mul (w_le_v _) (w_le_v _) (w_nonneg _) (v_nonneg _)

private theorem w_square_le (u : ℝ) : w u^2≤w u := by
  rw [sq];exact mul_le_of_le_one_right (w_nonneg _) ((w_le_v _).trans (v_le_one _))

theorem w_square_integral_bound : (∫ u,w u^2) ∈ Icc (0:ℝ) 1 := by
  have hi : Integrable (fun u=>w u^2) := w_integrable.mono' (w_continuous.pow 2).aestronglyMeasurable
    (ae_of_all _ fun u=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact w_square_le u)
  exact ⟨integral_nonneg (fun _=>sq_nonneg _),(integral_mono hi w_integrable w_square_le).trans_eq integral_w⟩

theorem count_density_moments (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    (hc : UnitCellL4 P X) {L : ℝ} (h1 : 1≤L) :
    let intensity := (processIntensity P X).toReal
    (∫ z,(windowCount (X z) L-1)^2 ∂P) = (∫ x,densityPair L x ∂absoluteLaw P X 2)/L^2 +
      intensity*(∫ u,w u^2)/L -2*intensity+1 := by
  dsimp only
  have hL : 0<L := by linarith
  let A := fun z => labelTest (X z) (densityPair L)
  let D := fun z => ∑' l : (X z).Label,w (l.1/L)^2
  let N := fun z => windowCount (X z) L
  let m := (processIntensity P X).toReal
  have iA := labelTest_L1 hX (integrable_product_windows (by decide : 0<2) (by decide) hX hc (density_pair_meas L) hL (density_pair_bound L))
  have iw : Integrable (fun u=>w u^2) := w_integrable.mono' (w_continuous.pow 2).aestronglyMeasurable
    (ae_of_all _ fun u=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact w_square_le u)
  have hD := linear_statistic_campbell hX hs (hm.lower hX (by decide : 1≤2)) (iw.comp_div hL.ne')
  have hDa : Integrable D P := hD.1
  have hDb : (∫ z,D z ∂P)=m*(L*(∫ u,w u^2)) := by
    simpa only [D,Measure.integral_comp_div (fun u=>w u^2) L,abs_of_pos hL,smul_eq_mul] using! hD.2
  have hN := linear_statistic_campbell hX hs (hm.lower hX (by decide : 1≤2)) (density_integrable hL)
  simp only [count_sum,density_mass hL,smul_eq_mul,mul_one] at hN
  have hNi : Integrable N P := hN.1
  have hNm : (∫ z,N z ∂P)=m := hN.2
  have hI : Integrable (fun x => (w (x/L):ℂ)) := (w_integrable.comp_div hL.ne').ofReal
  have hw := ae_summable_window hX hs hm (Complex.continuous_ofReal.measurable.comp (w_continuous.measurable.comp (measurable_id.div_const L))) hI (w_cellEnvelope h1)
  have hq : ∀ᵐ z ∂P,N z^2=(A z+D z)/L^2 := by
    filter_upwards [hw] with z hz
    let a (l : (X z).Label) := w (l.1/L)
    have h : Summable (fun l=>‖a l‖) := by simpa only [a,Function.comp_apply,id_eq,Complex.norm_real] using! hz
    have ht := tsum_split_label_pairs (fun p : (X z).Label×(X z).Label => a p.1*a p.2) (summable_mul_of_summable_norm h h)
    change ((∑' l,a l)/L)^2 = _
    rw [div_pow,sq (∑' l,a l),tsum_mul_tsum_of_summable_norm h h,ht]
    simp only [A,D,labelTest,densityPair,a,sq]
  have hQ : Integrable (fun z=>N z^2) P := ((iA.1.add hDa).div_const (L^2)).congr (hq.mono (fun _ he => he.symm))
  have hU : (∫ z,N z^2 ∂P) = (∫ x,densityPair L x ∂absoluteLaw P X 2)/L^2 + m*(∫ u,w u^2)/L := by
    rw [integral_congr_ae hq,integral_div,integral_add iA.1 hDa,iA.2,hDb,add_div]
    field_simp [hL.ne'] <;> ring
  change (∫ z,(N z-1)^2 ∂P)=_
  simp_rw [show ∀ z : Ω,(N z-1)^2=N z^2-2*N z+1 by intro; ring]
  have hsub : Integrable (fun z=>N z^2-2*N z) P := hQ.sub (hNi.const_mul 2)
  rw [integral_add hsub (integrable_const (1:ℝ)),
    integral_sub hQ (hNi.const_mul 2),integral_const_mul,integral_const,hU,hNm]
  simp [m]

#print axioms count_density_moments
end Work2.W8
