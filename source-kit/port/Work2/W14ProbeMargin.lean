module

public import Work2.W8RationalProbes

@[expose] public section

/-! Positive rational margins for all seventeen tags. We use the common
margin t for the entire family except the triple, where the rational
regularization parameters supply the exact remaining bandwidth. -/
open Set MeasureTheory
open scoped FourierTransform
namespace Work2.W8
open Model Quantitative Cutoffs QuantWindows Band

def rationalProbeMargin (t : ℚ) : CertificateTag → ℚ
  | .triple =>
    let n := tripleAccuracyIndex t
    2 - (2*tripleR n + (tripleAnchorBand n + 4*tripleA n))
  | _ => t

noncomputable section

private theorem width_cellTensor (F : SchwartzMap ℝ ℂ) {d : ℝ}
    (hd : tsupport (𝓕 (F : ℝ → ℂ)) ⊆ Icc (-d) d) (n : ℕ)
    (ξ : Coordinates (n+1)) (h : ξ ∈ Function.support (fourier (cellTensor F n))) :
    bandwidth ξ ≤ ((n+1:ℕ):ℝ)*d := by
  calc
    bandwidth ξ ≤ ∑ _i : Fin (n+1), d := by
      apply Finset.sum_le_sum
      intro i _
      apply abs_le.mpr
      apply hd
      apply subset_tsupport
      intro he
      exact h (by rw [fourier_cellTensor]; exact Finset.prod_eq_zero (Finset.mem_univ i) he)
    _ = _ := by simp

theorem width_anchoredPair (w f : SchwartzMap ℝ ℂ) {d b : ℝ}
    (hw : tsupport (SchwartzMap.fourierTransformCLM ℝ w) ⊆ Icc (-d) d)
    (hf : tsupport (SchwartzMap.fourierTransformCLM ℝ f) ⊆ Icc (-b) b)
    (ξ : Coordinates 2) (h : ξ ∈ Function.support (fourier (anchoredPair w f))) :
    bandwidth ξ ≤ d + 2*b := by
  change fourier (anchoredPair w f) ξ ≠ 0 at h
  rw [fourier_anchoredPair] at h
  have h₁ := abs_le.mpr (hw (subset_tsupport _ (left_ne_zero_of_mul h)))
  have h₂ := abs_le.mpr (hf (subset_tsupport _ (right_ne_zero_of_mul h)))
  have h₃ := abs_sub (ξ 0+ξ 1) (ξ 1)
  rw [add_sub_cancel_right] at h₃
  rw [bandwidth,Fin.sum_univ_two]
  linarith

private theorem width_tripleTest {r a B : ℝ} (hr : 0≤r) (ha : 0<a) (hB : 0<B)
    (ξ : Coordinates 3) (h : ξ ∈ Function.support (fourier (tripleTest r a B ha hB))) :
    bandwidth ξ ≤ 2*r + (B+4*a) := by
  let χ := anchoredTriple (paperAnchor B hB) (dilateSchwartz chiTest a ha)
  have hh : ∀ η ∈ tsupport (fourier χ), ∑ i, |η i| ≤ B+4*a :=
    fun η hη => bandwidth_anchoredTriple _ _ (paperAnchor_band hB)
      (dilateSchwartz_support chiTest a ha chiTest_band) hη
  have he : (⇑(tripleTest r a B ha hB)) = fun x => absoluteTriple r x * χ x :=
    funext (regularizedTriple_apply r χ)
  rw [he] at h
  exact tsupport_absoluteTriple_cutoff hr χ.continuous.measurable χ.integrable hh (subset_tsupport _ h)

private theorem width_taper {n : ℕ} {a b : ℝ} {F : Coordinates n → ℂ}
    (hb : HasBand b F) (ha : 0<a) (G : SchwartzMap (Coordinates n) ℂ)
    (hg : ∀ x, G x=F x*∏ i, (chi (a*x i):ℂ)) (ξ : Coordinates n)
    (h : ξ ∈ Function.support (fourier G)) :
    bandwidth ξ ≤ b+n*a := by
  obtain ⟨μ,hμ,hfreq,hF⟩ := hb
  obtain ⟨χ,hχ,hχb⟩ := taperSchwartz (n:=n) ha
  have eqG (x) : G x = F x*χ x := by rw [hg,hχ]
  have hs := tsupport_spectral_cutoff_subset μ (u:=id) measurable_id (a:=fun _ => (1:ℂ))
    measurable_const (integrable_const _) χ.continuous.measurable χ.integrable
    (K:={u : Coordinates n | bandwidth u ≤ b+n*a}) (isClosed_le (continuous_bandwidth n) continuous_const)
  simp only [one_mul,id_eq,←hF,←eqG] at hs
  exact hs (hfreq.mono (fun u hu η hη => (bandwidth_add u η).trans (add_le_add hu (hχb η hη))))
    (subset_tsupport _ h)

-- This is the private two_site_diff proof of W8LinearCertificateBand.
-- Keep the frozen W8 API unchanged and expose only the new width theorem.
private theorem differenceBandForMargin {t : ℝ} (ht : 0<t) (hu : t≤1/16) :
    HasBand (2*(1/2+t)) (fun x : Coordinates 2 => (markDiff t ht (x 1-x 0):ℂ)) := by
  let K := polynomialKernel t ht
  let c : Coordinates 2 := site 1 1 + site 0 (-1)
  have he (x : Coordinates 2) : (∑ k,x k*c k)=x 1-x 0 := by
    simp only [c,Pi.add_apply,mul_add,Finset.sum_add_distrib,site_eval];ring
  have hc : bandwidth c ≤ 2 := by
    have h := bandwidth_add (site (1:Fin 2) 1) (site 0 (-1));norm_num [c,site_width] at h ⊢;exact h
  have hb : Function.support (difference K) ⊆ Icc (-(1/2+t)) (1/2+t) := by
    intro u hu'
    by_contra hh
    have ha : edge K u=0 := image_eq_zero_of_notMem_tsupport (fun h => hh (by
      have H := window_support K (1/2) h;exact ⟨by linarith [H.1],H.2⟩))
    have hi : inner K u=0 := image_eq_zero_of_notMem_tsupport (fun h => hh (by
      have H := inner_support K h;exact ⟨by linarith [H.1],by linarith [H.2]⟩))
    exact hu' (by simp [difference,ha,hi])
  obtain ⟨μ,hm,hb',hr⟩ := linear_density c (difference_integrable K) (difference_nonneg K ht.le) hb
  refine ⟨μ,hm,hb'.mono (fun _ h => h.trans (by nlinarith [mul_nonneg (show 0≤1/2+t by linarith) (sub_nonneg.mpr hc)])),?_⟩
  intro x
  rw [←hr];simp only [he]
  unfold markDiff edgePolynomial innerPolynomial
  change (((inverse (window K (1/2)) _).re-(inverse (window K (1/2-2*t)) _).re : ℝ):ℂ) = _
  rw [Complex.ofReal_sub,window_real,window_real]
  exact (inverseWeight_sub (window_integrable K _) (window_integrable K _) _).symm

private theorem window_formula_band {t a : ℝ} (ht : 0<t) (hu : t≤1/16)
    (ha : 0<a) (hat : a≤t/2) (i : WindowTag) :
    ∃ b, HasBand b (fun x => (windowFormula t ht i x : ℂ)) ∧ b+i.order*a ≤ 2-t := by
  have hL : 0 < Lscale t := by unfold Lscale; positivity
  have h := (div_le_iff₀ ht).1 (Lscale_lower ht (by linarith : t≤1))
  have hdiv : 1/Lscale t ≤ t/10^4 := (div_le_iff₀ hL).2 (by linarith)
  have hd : 1/(4*Lscale t) ≤ t/10^4 := (div_le_iff₀ (by positivity)).2 (by linarith)
  cases i with
  | density =>
    let b := 1/(4*Lscale t)
    have H i := (v_site (n:=2) i hL).mul (v_site i hL)
    refine ⟨(b+b)+(b+b),?_,?_⟩
    · change HasBand _ (fun x => (densityPair (Lscale t) x:ℂ))
      simpa only [densityPair,w,pow_two,Complex.ofReal_mul] using! (H 0).mul (H 1)
    · simp only [WindowTag.order,b,Nat.cast_ofNat]
      linarith
  | mean =>
    refine ⟨_,weighted_edge_band (0:Fin 2) 1 hL ht hu,?_⟩
    simp only [WindowTag.order,Nat.cast_ofNat]
    linarith
  | difference =>
    have hh := ((v_site (0:Fin 2) hL).mul (v_site 1 hL)).mul (differenceBandForMargin ht hu)
    refine ⟨1/(4*Lscale t)+1/(4*Lscale t)+2*(1/2+t),?_,?_⟩
    · change HasBand _ (fun x : Coordinates 2 => (pairKernel (markDiff t ht) (Lscale t) x:ℂ))
      simpa only [pairKernel,weightedEdge,Complex.ofReal_mul] using! hh
    · simp only [WindowTag.order,Nat.cast_ofNat]
      linarith
  | square d =>
    refine ⟨_,diagram_band d hL ht hu,?_⟩
    have h₄ : ((WindowTag.square d).order:ℝ) ≤ 4 := by
      cases d <;> norm_num [WindowTag.order,PairDiagram.arity]
    linarith [mul_le_mul_of_nonneg_right h₄ ha.le]

private theorem window_bundle_width {t : ℚ} (ht : 0<t) (hu : t≤1/16) (i : WindowTag)
    (ξ : Coordinates i.order) (h : ξ ∈ Function.support (fourier (windowBundle ht hu i))) :
    bandwidth ξ ≤ 2-(t:ℝ) := by
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht
  have hu' : (t:ℝ) ≤ 1/16 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using!
    (show (t:ℝ)≤((1/16:ℚ):ℝ) by exact_mod_cast hu)
  have ha : 0<(windowTaperQ t:ℝ) := by exact_mod_cast windowTaperQ_pos ht
  obtain ⟨b,hb,hs⟩ := window_formula_band ht' hu' ha (windowTaperQ_band t) i
  exact (width_taper hb ha _ (windowBundle_formula ht hu i) ξ h).trans hs

theorem rationalProbe_margin {t : ℚ} (ht : 0<t) (hu : t≤1/16) (i : CertificateTag) :
    0<rationalProbeMargin t i ∧ ∀ ξ∈Function.support (fourier (rationalProbe ht hu i).test),
      bandwidth ξ≤2-(rationalProbeMargin t i:ℝ) := by
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht
  have hu' : (t:ℝ) ≤ 1/16 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using!
    (show (t:ℝ)≤((1/16:ℚ):ℝ) by exact_mod_cast hu)
  cases i with
  | intensity =>
    refine ⟨ht,fun ξ h => ?_⟩
    apply (width_cellTensor (paperAnchor 1 (by norm_num)) (paperAnchor_band _) 0 ξ h).trans
    change _ ≤ 2-(t:ℝ)
    norm_num
    linarith
  | cell i =>
    refine ⟨ht,fun ξ h => ?_⟩
    apply (width_cellTensor cellMajorant cellMajorant_band i.val ξ h).trans
    have hi : ((i.val+1:ℕ):ℝ) ≤ 4 := by exact_mod_cast i.isLt
    change _ ≤ 2-(t:ℝ)
    linarith
  | central =>
    refine ⟨ht,fun ξ h => ?_⟩
    have hf : tsupport (𝓕 ((centralPhysical t ht') : ℝ → ℂ)) ⊆ Icc (-(1-(t:ℝ))) (1-(t:ℝ)) := by
      apply (physicalTest_band _ _ _).trans;apply Icc_subset_Icc <;> linarith
    apply (width_anchoredPair _ _ (paperAnchor_band ht') hf ξ h).trans
    change _ ≤ 2-(t:ℝ)
    linarith
  | window i => exact ⟨ht,window_bundle_width ht hu i⟩
  | triple =>
    let n := tripleAccuracyIndex t
    obtain ⟨_,hr,_,ha,hB,hm,_⟩ := triple_parameters_at n
    have hcast : (rationalProbeMargin t .triple:ℝ) =
        2-(2*(tripleR n:ℝ)+((tripleAnchorBand n:ℝ)+4*(tripleA n:ℝ))) := by
      rw [rationalProbeMargin];push_cast;rfl
    refine ⟨?_,fun ξ h => ?_⟩
    · have hh : 0 < (rationalProbeMargin t .triple:ℝ) := by rw [hcast];linarith
      exact_mod_cast hh
    · rw [hcast,sub_sub_cancel]
      exact width_tripleTest (by linarith) ha hB ξ h

#print axioms rationalProbeMargin
#print axioms rationalProbe_margin
end
end Work2.W8
