module

public import Work2.W9CertificateApplication
public import Work2.W9SchwartzTransfer
public import Work2.RiemannCellReduction

@[expose] public section

/-! Real-parameter arithmetic stability on actual zeros. The second endpoint
ranges over every positive ordinate, even when its unfolded coordinate is
nonpositive. The signed restricted correlations and the printed counting
inequality are explicit arithmetic inputs in the terminal theorem. -/
noncomputable section
open Filter MeasureTheory Set Finset Classical
open scoped Topology
namespace Work2.Arithmetic
open W10 Quantitative

/-- The first endpoint is always positive in unfolded coordinates. A partner
below or at height one still has to be counted when its displacement qualifies. -/
def lowPartnerCount (h : normalizedCounting) (V : ℝ) (s : Set ℝ) :=
  ((((ordinates h).prefixSites V) ×ˢ (univ : Finset LowLabel)).filter
    (fun p => phi p.2.1.val-(ordinates h).y p.1 ∈ s)).card

def fullShortDensity (h : normalizedCounting) (d V : ℝ) :=
  (((ordinates h).shortCount d V:ℝ)+lowPartnerCount h V (Icc (-d) d))/V

def fullDefectDensity (h : normalizedCounting) (M δ V : ℝ) :=
  (((ordinates h).defectCount M δ V:ℝ)+lowPartnerCount h V (W8.defectSet M δ))/V

private theorem low_phi_nonpos (p : LowLabel) : phi p.1.val≤0 :=
  div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos p.1.property.1.le (Real.log_nonpos p.1.property.1.le p.1.property.2.1)) (by positivity)

theorem low_partner_bound (h : normalizedCounting) (V M : ℝ) (s : Set ℝ)
    (hs : ∀ u∈s, |u|≤M) :
    lowPartnerCount h V s ≤ (((ordinates h).prefixSites M) ×ˢ (univ : Finset LowLabel)).card := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨_,hg⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_product.mpr ⟨((ordinates h).mem_prefix _ _).mpr ?_,Finset.mem_univ _⟩
  have hb := (abs_le.mp (hs _ hg)).1
  linarith [low_phi_nonpos p.2]

theorem low_partner_vanish (h : normalizedCounting) (M : ℝ) (s : Set ℝ)
    (hs : ∀ u∈s,|u|≤M) :
    Tendsto (fun V:ℝ => (lowPartnerCount h V s:ℝ)/V) atTop (𝓝 0) := by
  let K := (((ordinates h).prefixSites M) ×ˢ (univ : Finset LowLabel)).card
  have H := (tendsto_inv_atTop_zero : Tendsto (fun V:ℝ => V⁻¹) atTop (𝓝 0)).const_mul (K:ℝ)
  simp only [mul_zero] at H
  apply squeeze_zero' _ _ H
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with V hv using div_nonneg (Nat.cast_nonneg _) hv.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with V hv
    rw [←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (low_partner_bound h V M s hs)) hv.le

theorem full_short_transfer (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth) {d : ℝ} (hd : 0≤d) :
    Tendsto (fun V => periodicIntensity V (Icc (-d) d)-fullShortDensity h d V) atTop (𝓝 0) := by
  have H := (short_transfer h hg d hd).sub (low_partner_vanish h d (Icc (-d) d) (fun u hu => abs_le.mpr hu))
  simp only [sub_zero] at H
  exact H.congr (fun V => by unfold fullShortDensity Ordinates.shortDensity;rw [add_div];ring)

theorem full_defect_transfer (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth) {M δ : ℝ} (hM : 0≤M) :
    Tendsto (fun V => periodicIntensity V (W8.defectSet M δ)-fullDefectDensity h M δ V) atTop (𝓝 0) := by
  have H := (defect_transfer h hg M δ hM).sub (low_partner_vanish h M (W8.defectSet M δ) (fun u hu => abs_le.mpr hu.2))
  simp only [sub_zero] at H
  exact H.congr (fun V => by unfold fullDefectDensity Ordinates.defectDensity;rw [add_div];ring)

theorem full_defect_mono (h : normalizedCounting) {m M d δ V : ℝ} (hm : m≤M) (hd : δ≤d) (hV : 0≤V) :
    fullDefectDensity h m d V ≤ fullDefectDensity h M δ V := by
  have hl : lowPartnerCount h V (W8.defectSet m d) ≤ lowPartnerCount h V (W8.defectSet M δ) := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp,hs⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp,⟨fun hh=>hs.1 (by
      obtain ⟨i,hi⟩ := hh;exact ⟨i,hi.trans_le hd⟩),⟨by linarith [hs.2.1],hs.2.2.trans hm⟩⟩⟩
  have h := defect_mono (ordinates h) hm hd hV
  unfold fullDefectDensity;rw [add_div,add_div]
  exact add_le_add h (div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) hV)

theorem real_corollary_from_signed (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (hσ : SignedStrictThroughFour h) (d eps : ℝ) (hd : 0<d) (hd' : d<1/2) (he : 0<eps) :
    let M := corollaryM eps
    let δ := radius M d
    ∃ V₀ : ℝ, ∀ V≥V₀, eps≤fullShortDensity h d V →
      (M⁻¹)^2≤fullDefectDensity h M δ V ∧ (M⁻¹)^2≤fullDefectDensity h (2*M) (δ/2) V := by
  let M := corollaryM eps
  let δ := radius M d
  have hM : 0<M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hδ := radius_pos hd' hM
  apply eventually_atTop.mp
  by_cases hsmall : eps≤25
  · have hrob := periodic_robust_of_signed h hg hσ d eps hd hd' he hsmall
    have hs := corollary_scale he hsmall
    have ha := (full_short_transfer h hg hd.le).eventually_const_lt (show -eps/4<0 by linarith)
    have hD := (full_defect_transfer (δ:=δ) h hg hM.le).eventually_lt_const (show 0<M⁻¹^2 by positivity)
    filter_upwards [hrob,ha,hD,eventually_gt_atTop (0:ℝ)] with V hh hA hdef hV
    intro hf
    have H : M⁻¹^2≤fullDefectDensity h M δ V := by
      by_contra! hn
      change periodicIntensity V (W8.defectSet M δ) - fullDefectDensity h M δ V < M⁻¹^2 at hdef
      have hp := hh (by change periodicIntensity V (W8.defectSet M δ)≤2*M⁻¹^2;linarith)
      rw [hs] at hp
      change -eps/4<periodicIntensity V (Icc (-d) d)-fullShortDensity h d V at hA
      linarith
    exact ⟨H,H.trans (full_defect_mono h (by linarith) (by change δ/2≤δ;linarith) hV.le)⟩
  · have hbig := short_mass_le_seven h hg d hd.le hd'.le
      (periodic_strict_of_signed h hg hσ (by decide) (by decide) _ largeEps_strict)
    have hlo := (low_partner_vanish h d (Icc (-d) d) (fun u hu=>abs_le.mpr hu)).eventually_lt_const (show (0:ℝ)<1 by norm_num)
    filter_upwards [hbig,hlo] with V hb hl
    intro hf
    change eps≤(((ordinates h).shortCount d V:ℝ)+_)/V at hf
    rw [add_div] at hf
    change ((ordinates h).shortCount d V:ℝ)/V≤7 at hb
    change (lowPartnerCount h V (Icc (-d) d):ℝ)/V<1 at hl
    exfalso;linarith

theorem arithmetic_stability_from_signed (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (hσ : SignedStrictThroughFour h) : ArithmeticStability (ordinates h) := by
  intro d hd hd' eps he
  let M := corollaryM eps
  have hM : 0<M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M,radius M d,M⁻¹^2,hM.le,radius_pos hd' hM,by positivity,?_⟩
  have H := corollary_from_periodic h hg (periodic_strict_of_signed h hg hσ (by decide) (by decide) _ largeEps_strict)
    (periodic_robust_of_signed h hg hσ) d eps hd hd' he
  exact H.mono (fun V hV H => (hV H).1)

theorem full_sequence_from_signed (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (hσ : SignedStrictThroughFour h) (V : ℕ→ℝ) (hV : Tendsto V atTop atTop)
    (hD : ∀ M δ : ℝ, 0<M → 0<δ → Tendsto (fun i=>fullDefectDensity h M δ (V i)) atTop (𝓝 0))
    {d : ℝ} (hd : 0<d) (hd' : d<1/2) :
    Tendsto (fun i=>fullShortDensity h d (V i)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds];intro e he
  let M := corollaryM e
  have hM : 0<M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨V₀,H⟩ := real_corollary_from_signed h hg hσ d e hd hd' he
  have hv := hV.eventually (eventually_ge_atTop V₀)
  have hh := (hD M (radius M d) hM (radius_pos hd' hM)).eventually_lt_const (show 0<M⁻¹^2 by positivity)
  filter_upwards [hv,hh,hV.eventually (eventually_gt_atTop 0)] with i hi hi' hz
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤fullShortDensity h d (V i) by unfold fullShortDensity;positivity)]
  exact lt_of_not_ge (fun hee => (not_le_of_gt hi') (H (V i) hi hee).1)

#print axioms real_corollary_from_signed
#print axioms arithmetic_stability_from_signed
#print axioms full_sequence_from_signed
end Work2.Arithmetic
