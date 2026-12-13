module

public import Work2.W8WeightedMoments
public import Work2.W8WindowTails
public import Work2.W8RobustEvents

@[expose] public section

/-! Positivity of the ordinary signed edge-minus-inner statistic and the
quadratic expectation estimate on every measurable aligned event. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Work2.W8
open Model Quantitative Cutoffs

private theorem sum_weighted_pairs {ι : Type*} (x a : ι→ℝ) (ha : ∀ i,0≤a i) (hs : Summable a)
    (b : ℝ→ℝ) : Summable (fun p : ι×ι=>a p.1*a p.2*(inverseWeight b (x p.2-x p.1)).re) := by
  let T := ∫ ξ,|b ξ|
  have hT : 0≤T := integral_nonneg (fun _=>abs_nonneg _)
  apply Summable.of_norm_bounded ((hs.mul_of_nonneg hs ha ha).mul_right T)
  intro p
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ha _)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_inverseWeight_le _)) (mul_nonneg (ha _) (ha _))

private theorem all_square_pos {ι : Type*} (x a : ι→ℝ) (ha : ∀ i,0≤a i) (hs : Summable a)
    {b : ℝ→ℝ} (hb : Integrable b) (h0 : 0≤b) :
    0 ≤ ∑' p : ι×ι,a p.1*a p.2*(inverseWeight b (x p.2-x p.1)).re := by
  classical
  let F (p : ι×ι) := a p.1*a p.2*(inverseWeight b (x p.2-x p.1)).re
  have hF : Summable F := sum_weighted_pairs x a ha hs b
  have hdiag : Tendsto (fun s : Finset ι => (s,s)) atTop atTop := by rw [←prod_atTop_atTop_eq]; exact tendsto_id.prodMk tendsto_id
  have hlim := hF.hasSum.comp (tendsto_finsetProd_atTop.comp hdiag)
  apply ge_of_tendsto hlim
  filter_upwards with s
  have h := finite_square_nonnegative s x a hb h0
  simp only [Complex.re_sum,←Complex.ofReal_mul,Complex.re_ofReal_mul] at h
  simpa [Function.comp_apply,Finset.sum_product,F] using! h

theorem ordinary_spectral_nonnegative (C : Config) {L : ℝ} (hL : 0<L)
    (hV : Summable (fun l : C.Label => QuantWindows.v (l.1/L)))
    {b : ℝ→ℝ} (hb : Integrable b) (h0 : 0≤b) :
    0 ≤ ordinaryPair C L (fun u => (inverseWeight b u).re) := by
  let a (l : C.Label) := QuantWindows.v (l.1/L)
  let f (u : ℝ) := (inverseWeight b u).re
  let F (p : C.Label×C.Label) := a p.1*a p.2*f (p.2.1-p.1.1)
  have h := all_square_pos (fun l : C.Label => l.1) a (fun l=>QuantWindows.v_nonneg _) hV hb h0
  have hsum : Summable F := sum_weighted_pairs _ a (fun l=>QuantWindows.v_nonneg _) hV b
  change 0 ≤ ∑' p,F p at h
  rw [tsum_split_label_pairs F hsum] at h
  have hdiag : (∑' l : C.Label, F (l,l))=(∑' l : C.Label,QuantWindows.w (l.1/L))*f 0 := by
    dsimp only [F,a]; simp only [sub_self,QuantWindows.w, pow_two,tsum_mul_right]
  rw [hdiag] at h
  change 0≤ (∑' l : Fin 2 ↪ C.Label, F (l 0,l 1))/L + f 0*((∑' l : C.Label,QuantWindows.w (l.1/L))/L)
  rw [←mul_div_assoc,mul_comm (f 0),←add_div]
  exact div_nonneg h hL.le

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω→Config}

theorem edge_ordinary_nonnegative (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2)
    {L t : ℝ} (hL : 1≤L) (ht : 0<t) :
    ∀ᵐ ω ∂P, 0≤ordinaryPair (X ω) L (fun u=>edgeMark t ht u-innerPolynomial t ht u) := by
  let K := polynomialKernel t ht
  have hp : 0<L := lt_of_lt_of_le zero_lt_one hL
  have he (u : ℝ) : edgeMark t ht u-innerPolynomial t ht u = (inverseWeight (difference K) u).re := by
    change _ = (inverseWeight (fun y => edge K y-inner K y) u).re
    have he : Integrable (edge K) := window_integrable K _
    have hi : Integrable (Cutoffs.inner K) := window_integrable K _
    rw [inverseWeight_sub hi he,Complex.sub_re]
    simp only [edgeMark,innerPolynomial,K,inverse_eq_inverseWeight]
  simp_rw [he]
  have hV := ae_summable_window hX hs hm
    (g:=fun z => (QuantWindows.v (z/L):ℂ))
    (Complex.continuous_ofReal.comp (QuantWindows.v_continuous.comp (continuous_id.div_const _))).measurable
    (QuantWindows.v_integrable.comp_div hp.ne').ofReal (QuantWindows.v_cellEnvelope hL)
  filter_upwards [hV] with ω hv
  apply ordinary_spectral_nonnegative _ hp _ (difference_integrable K) (difference_nonneg K ht.le)
  simpa only [Complex.norm_real,Real.norm_of_nonneg (QuantWindows.v_nonneg _)] using! hv

theorem edge_pair_dominated (hX : Measurable X) (hc : UnitCellL4 P X) {L t : ℝ} (hL : 0<L)
    (ht : 0<t) (hu : t<1/8) :
    ∀ᵐ ω ∂P, weightedPair (X ω) L (edgeMark t ht) ≤ weightedPair (X ω) L (innerPolynomial t ht) +
      ordinaryPair (X ω) L (fun u=>edgeMark t ht u-innerPolynomial t ht u) := by
  have ha := weightedPair_sub_ae (edgeMark_continuous ht).measurable (innerPolynomial_continuous ht).measurable
    (edge_mark_le_one ht hu) (inner_mark_le_one ht hu) hX hc hL
  have h0 : 0≤edgeMark t ht 0-innerPolynomial t ht 0 := by
    let K := polynomialKernel t ht
    change 0≤(inverse (edge K) 0).re-(inverse (inner K) 0).re
    simp only [inverse_zero,integral_complex_ofReal,Complex.ofReal_re]
    have he : Integrable (edge K) := window_integrable K _
    have hi : Integrable (Cutoffs.inner K) := window_integrable K _
    rw [←integral_sub he hi]
    exact integral_nonneg (difference_nonneg K ht.le)
  filter_upwards [ha] with ω hω
  have hw : 0≤windowCount (X ω) L := div_nonneg (tsum_nonneg fun _=>QuantWindows.w_nonneg _) hL.le
  unfold ordinaryPair
  rw [hω]
  dsimp only
  linarith only [mul_nonneg h0 hw]

#print axioms ordinary_spectral_nonnegative
#print axioms edge_ordinary_nonnegative
#print axioms edge_pair_dominated
end Work2.W8
