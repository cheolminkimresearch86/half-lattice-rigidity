module

public import Work2.PositiveBand
public import Work2.W8QuantPhysical
public import Work2.W8WindowBand
public import Work2.W8NyquistScales

@[expose] public section

/-! Every tapered labelled diagram (including repeated slots) is a genuine
strict-band Schwartz test for the printed polynomial inner cutoff. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal
namespace Work2.Band
open Model W8 QuantWindows Cutoffs

theorem linear_density {n : ℕ} {r : ℝ} {g : ℝ → ℝ} (c : Coordinates n)
    (hi : Integrable g) (hg : ∀ u,0≤g u) (hs : Function.support g ⊆ Icc (-r) r) :
    HasBand (r*bandwidth c) (fun x => inverseWeight g (∑ i,x i*c i)) := by
  let base : Measure ℝ := volume.restrict (Icc (-r) r)
  let w := fun u => ENNReal.ofReal (g u)
  let μ := base.withDensity w
  let U := fun (u : ℝ) (i : Fin n) => u*c i
  have hbase : Integrable g base := hi.restrict
  haveI : IsFiniteMeasure μ := isFiniteMeasure_withDensity
    ((lintegral_ofReal_le_lintegral_enorm g).trans_lt hbase.2).ne
  have hU : Measurable U := Measurable.of_eval (fun _ => measurable_id.mul_const _)
  refine ⟨μ.map U,inferInstance,?_,?_⟩
  · apply (ae_map_iff hU.aemeasurable (measurableSet_le (continuous_bandwidth n).measurable measurable_const)).2
    have hb : ∀ᵐ u ∂μ, u ∈ Icc (-r) r := (withDensity_absolutelyContinuous base w).ae_le (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hb] with u hu
    dsimp [U,bandwidth];simp_rw [abs_mul];rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr hu) (sum_nonneg (fun _ _ => abs_nonneg _))
  · intro x
    have hc : Continuous (fun u : Coordinates n => coordinateWave u x) := by unfold coordinateWave;fun_prop
    change inverseWeight g _ = _
    rw [integral_map hU.aemeasurable hc.aestronglyMeasurable]
    change _ = ∫ u, coordinateWave (U u) x ∂base.withDensity w
    rw [integral_withDensity_eq_integral_toReal_smul₀ (f:=w) (g:=fun u => coordinateWave (U u) x) (show AEMeasurable w base from ENNReal.measurable_ofReal.comp_aemeasurable hbase.aemeasurable)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    unfold inverseWeight
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc (-r) r)
      (f:=fun u => (g u:ℂ)*modulation u (∑ i,x i*c i)) (fun u hu => by
        have hh : g u=0 := by by_contra h;exact hu (hs h)
        simp only [hh,Complex.ofReal_zero,zero_mul])]
    apply integral_congr_ae
    filter_upwards with u
    simp only [w, ENNReal.toReal_ofReal (hg u),Complex.real_smul]
    congr 1
    unfold modulation coordinateWave U
    rw [show (∑ i,x i*(u*c i)) = u*∑ i,x i*c i by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring]
    ring_nf

def site {n : ℕ} (i : Fin n) (s : ℝ) : Coordinates n := Pi.single i s

theorem site_eval {n : ℕ} (i : Fin n) (s : ℝ) (x : Coordinates n) :
    (∑ j,x j*(site i s j))=x i*s := by classical simp [site,Pi.single_apply]

theorem site_width {n : ℕ} (i : Fin n) (s : ℝ) :
    bandwidth (site i s)=|s| := by classical simp [site,bandwidth,Pi.single_apply,apply_ite abs]

theorem v_site {n : ℕ} (i : Fin n) {L : ℝ} (hL : 0<L) :
    HasBand (1/(4*L)) (fun x : Coordinates n => (v (x i/L):ℂ)) := by
  have h := linear_density (r:=1/4) (site i L⁻¹) (vKernel.integrable.div_const normFactor)
    (fun u => div_nonneg (vKernel.nonneg u) (by linarith [normFactor_gt_one]))
    (fun u hu => by
      have hh : vKernel.density u ≠ 0 := fun he => hu (by simp [he])
      convert! vKernel.support hh using 1 <;> norm_num)
  convert! h using 1
  · rw [site_width,abs_of_pos (inv_pos.mpr hL)];ring
  · funext x;rw [v_inverse_representation,site_eval]; congr 1

theorem window_real {t : ℝ} (K : Kernel t) (r x : ℝ) :
    ((inverse (window K r) x).re:ℂ)=inverseWeight (window K r) x := by
  rw [←inverse_eq_inverseWeight]
  have h : star (inverse (window K r) x)=inverse (window K r) x := by
    unfold inverse
    change (starRingEnd ℂ) _ = _
    rw [← integral_conj,← integral_neg_eq_self (fun u => modulation u x * (window K r u:ℂ))]
    apply integral_congr_ae
    exact ae_of_all _ (fun u => by simp [modulation,← Complex.exp_conj,window_even,Complex.conj_ofNat])
  apply Complex.ext
  · simp
  · have hh := congrArg Complex.im h
    simp at hh ⊢
    linarith

theorem inner_edge {n : ℕ} (i j : Fin n) {t : ℝ} (ht : 0<t) (ht' : t≤1/16) :
    HasBand (2*(1/2-t)) (fun x : Coordinates n => (innerPolynomial t ht (x j-x i):ℂ)) := by
  let K := polynomialKernel t ht
  let c := site j 1 + site i (-1)
  have he (x : Coordinates n) : (∑ k,x k*c k)=x j-x i := by
    simp only [c,Pi.add_apply,mul_add,Finset.sum_add_distrib,site_eval];ring
  have hc : bandwidth c ≤ 2 := by
    have h := bandwidth_add (site j 1) (site i (-1));norm_num [c,site_width] at h ⊢;exact h
  obtain ⟨μ,hm,hb,hr⟩ := linear_density (r:=1/2-t) c (window_integrable K (1/2-2*t))
    (window_nonneg K _) (fun u hu => by
      have h := inner_support K (subset_tsupport _ hu);exact ⟨by linarith [h.1],h.2⟩)
  refine ⟨μ,hm,hb.mono (fun u hu => hu.trans (by nlinarith [mul_nonneg (show 0≤1/2-t by linarith) (sub_nonneg.mpr hc)])),?_⟩
  intro x
  rw [←hr];simp only [he]
  exact window_real K _ _

theorem weighted_edge_band {n : ℕ} (i j : Fin n) {L t : ℝ} (hL : 0<L)
    (ht : 0<t) (ht' : t≤1/16) :
    HasBand (1/(4*L)+1/(4*L)+2*(1/2-t)) (fun x : Coordinates n =>
      (weightedEdge v (innerPolynomial t ht) L (x i) (x j):ℂ)) := by
  simpa only [weightedEdge,Complex.ofReal_mul] using
    (((v_site i hL).mul (v_site j hL)).mul (inner_edge i j ht ht'))

theorem diagram_band (d : PairDiagram) {L t : ℝ} (hL : 0<L)
    (ht : 0<t) (ht' : t≤1/16) :
    HasBand (1/L+4*(1/2-t)) (fun x => (weightedDiagram d v (innerPolynomial t ht) L x:ℂ)) := by
  have h := (weighted_edge_band (d.slots 0) (d.slots 1) hL ht ht').mul
    (weighted_edge_band (d.slots 2) (d.slots 3) hL ht ht')
  rw [show 1/L+4*(1/2-t)=(1/(4*L)+1/(4*L)+2*(1/2-t))+(1/(4*L)+1/(4*L)+2*(1/2-t)) by field_simp <;> ring]
  simpa only [weightedDiagram,Complex.ofReal_mul] using! h

theorem strict_diagram (d : PairDiagram) {t a : ℝ} (ht : 0<t) (ht' : t≤1/16)
    (ha : 0<a) (hat : a≤t/2) :
    ∃ G : SchwartzMap (Coordinates d.arity) ℂ, StrictTest G ∧ ∀ x,
      G x=(weightedDiagram d v (innerPolynomial t ht) (Quantitative.Lscale t) x:ℂ)*
        ∏ i, (chi (a*x i):ℂ) := by
  have hl : 0<Quantitative.Lscale t := by unfold Quantitative.Lscale;positivity
  apply strict_taper (diagram_band d hl ht ht') ha
  have h := Quantitative.Lscale_lower ht (by linarith : t≤1)
  have hdiv : 1/(Quantitative.Lscale t) ≤ t/10^4 := by
    apply (div_le_iff₀ hl).2
    have hh := (div_le_iff₀ ht).1 h
    linarith
  have hd : (d.arity:ℝ)≤4 := by cases d <;> norm_num [PairDiagram.arity]
  nlinarith [mul_le_mul_of_nonneg_right hd ha.le]

theorem strict_pair_kernel {t a : ℝ} (ht : 0<t) (ht' : t≤1/16) (ha : 0<a) (hat : a≤t/2) :
    ∃ G : SchwartzMap (Coordinates 2) ℂ, StrictTest G ∧ ∀ x,
      G x=(pairKernel (innerPolynomial t ht) (Quantitative.Lscale t) x:ℂ)*∏ i, (chi (a*x i):ℂ) := by
  have hl : 0<Quantitative.Lscale t := by unfold Quantitative.Lscale;positivity
  apply strict_taper (weighted_edge_band 0 1 hl ht ht') ha
  have h := (div_le_iff₀ ht).1 (Quantitative.Lscale_lower ht (by linarith : t≤1))
  have hdiv : 1/(4*Quantitative.Lscale t) ≤ t/10^4 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  push_cast
  linarith only [ht,hat,hdiv]
end Work2.Band
