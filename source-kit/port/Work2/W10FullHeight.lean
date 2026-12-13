module

public import Work2.ArithmeticPhysicalBase

public import Work2.W10Arithmetic

@[expose] public section

/-! Finite bookkeeping below height one where t log(t) need not be positive.
This avoids importing a numerical lower bound for the first positive zero. -/
noncomputable section
open Filter Finset Set
open scoped Topology
namespace Work2.Arithmetic
open Work2.W10

def lowSimple (T : ℝ) := ((lowPrefix T).filter (fun i => multiplicity i.1.val=1)).card

def fullCount (h : normalizedCounting) (T : ℝ) :=
  (lowPrefix T).card + ((ordinates h).prefixSites (phi T)).card

def fullSimple (h : normalizedCounting) (T : ℝ) := lowSimple T + simpleCountAboveOne h T

def crossCount (h : normalizedCounting) (T ell : ℝ) : ℕ := by
  classical
  exact (((lowPrefix T) ×ˢ ((ordinates h).heightWindow
      (fun i => (occurrenceOrder h i).height) 0 T)).filter
    (fun ij => |(occurrenceOrder h ij.2).height-ij.1.1.val| * Real.log T/(2*Real.pi)≤ell)).card

def lowPairs (T ell : ℝ) : ℕ := by
  classical
  exact ((lowPrefix T ×ˢ lowPrefix T).filter (fun (p : LowLabel×LowLabel) =>
    p.1≠p.2 ∧ |p.1.1.val-p.2.1.val| * Real.log T/(2*Real.pi) ≤ ell)).card

/-- The four disjoint height classes of ordered distinct-label pairs, including
the two orientations of each low-high pair. -/
def fullPairs (h : normalizedCounting) (T ell : ℝ) :=
  (ordinates h).heightShort (fun i => (occurrenceOrder h i).height) 0 T ell +
    2*crossCount h T ell + lowPairs T ell

theorem low_terms_bounded (h : normalizedCounting) (ell : ℝ) :
    ∃ C : ℕ, ∀ᶠ T : ℝ in atTop, 2*crossCount h T ell + lowPairs T ell ≤ C := by
  classical
  let small := (ordinates h).prefixSites (phi 2)
  let L := Fintype.card LowLabel
  refine ⟨2*(L*small.card)+L*L,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (max (2*Real.pi*ell) 0))]
    with T hT
  have hl : 0<Real.log T := (le_max_right _ _).trans_lt hT
  have hM := (le_max_left _ _).trans_lt hT
  have hc : crossCount h T ell ≤ L*small.card := by
    unfold crossCount
    rw [show L*small.card=(Finset.univ (α:=LowLabel) ×ˢ small).card by simp [L]]
    apply Finset.card_le_card
    intro ⟨a,i⟩ hi
    obtain ⟨_,hp⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩
    apply ((ordinates h).mem_prefix _ _).mpr
    apply phi_strict.monotoneOn (occurrenceOrder h i).property.1.le (by norm_num : (1:ℝ)≤2)
    have hp' := (div_le_iff₀ (show 0<2*Real.pi by positivity)).mp hp
    have hgap : |(occurrenceOrder h i).height-a.1.val| ≤ 1 := by
      by_contra! hn
      nlinarith [mul_lt_mul_of_pos_right hn hl]
    change (occurrenceOrder h i).height ≤ 2
    linarith [(abs_le.mp hgap).2,a.1.property.2.1]
  have hlo : lowPairs T ell ≤ L*L := by
    apply (Finset.card_filter_le _ _).trans
    rw [Finset.card_product]
    apply Nat.mul_le_mul <;> exact (Finset.card_le_univ _)
  omega

theorem normalized_low_remainder {f : ℝ→ℕ} (C : ℕ) (h : ∀ᶠ T : ℝ in atTop, f T≤C) :
    Tendsto (fun T => (f T:ℝ)/phi T) atTop (𝓝 0) := by
  have ht := (tendsto_inv_atTop_zero.comp phi_infty).const_mul (C:ℝ)
  simp only [mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [phi_infty.eventually (eventually_gt_atTop 0)] with T hT using div_nonneg (Nat.cast_nonneg _) hT.le
  · filter_upwards [h,phi_infty.eventually (eventually_gt_atTop 0)] with T hc hp
    change _ ≤ _*(phi T)⁻¹
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) hp.le

theorem full_intensity (h : normalizedCounting) :
    Tendsto (fun T => (fullCount h T:ℝ)/phi T) atTop (𝓝 1) := by
  have hlo := normalized_low_remainder (Fintype.card LowLabel) (Filter.Eventually.of_forall
    (fun T => Finset.card_le_univ (lowPrefix T)))
  have hh := (normalized_enumeration h).comp phi_infty
  simpa [fullCount,add_div,Function.comp_def] using hlo.add hh

/-- Any positive zero corresponds under RH to a height in one of the two
label classes, including the small range excluded by positive unfolding. -/
theorem positive_zero_height_classes (h : normalizedCounting) (rh : RiemannHypothesis)
    {s : ℂ} (hz : riemannZeta s=0) (hs : 0<s.im) :
    (∃ a : LowLabel, a.1.val=s.im) ∨ (∃ i : ℕ, (occurrenceOrder h i).height=s.im) := by
  have he := positive_zero_on_line rh hz hs
  have hz' : riemannZeta (line s.im)=0 := (congrArg riemannZeta he).symm.trans hz
  have hp := (multiplicity_pos_iff _).mpr hz'
  rcases le_or_gt s.im 1 with hl|hl
  · exact Or.inl ⟨⟨⟨s.im,hs,hl,hz'⟩,⟨0,hp⟩⟩,rfl⟩
  · let a : Occurrence := ⟨toLex (s.im,0),hl,hp⟩
    exact Or.inr ⟨(occurrenceOrder h).symm a,congrArg Occurrence.height ((occurrenceOrder h).apply_symm_apply a)⟩

/-- ESH for all positive heights, even if there are zeros in (0,1]. The second
conclusion bounds all distinct labels at distance at most ell. -/
theorem full_height_ESH (h : normalizedCounting) (hm : MomentThree (ordinates h))
    (hs : ArithmeticStability (ordinates h)) (hg : GapCondition (ordinates h)) :
    Tendsto (fun T => (fullSimple h T:ℝ)/fullCount h T) atTop (𝓝 1) ∧
    ∀ ell : ℝ, 0<ell → ell<1/2 → Tendsto (fun T => (fullPairs h T ell:ℝ)/fullCount h T) atTop (𝓝 0) := by
  obtain ⟨hA,hS,hP,_⟩ := zeta_gap_transfer h hm hs hg
  have hN := (normalized_enumeration h).comp phi_infty
  have hF := full_intensity h
  have hpos := phi_infty.eventually (eventually_gt_atTop 0)
  have hhigh : ∀ᶠ T : ℝ in atTop, 0<((ordinates h).prefixSites (phi T)).card := by
    have ht := hN.eventually_const_lt (show (0:ℝ)<1 by norm_num)
    filter_upwards [ht,hpos] with T hT hp
    by_contra! hh
    have hc : ((ordinates h).prefixSites (phi T)).card=0 := Nat.eq_zero_of_le_zero hh
    simpa [hc,Function.comp_def] using hT
  have res (f g : ℝ→ℕ) (c : ℝ)
      (hf : Tendsto (fun T => (f T:ℝ)/((ordinates h).prefixSites (phi T)).card) atTop (𝓝 c))
      (hlo : Tendsto (fun T => (g T:ℝ)/phi T) atTop (𝓝 0)) :
      Tendsto (fun T => ((f T:ℝ)+g T)/fullCount h T) atTop (𝓝 c) := by
    have ht := ((hf.mul hN).add hlo).div hF (by norm_num)
    simp only [mul_one,add_zero,div_one] at ht
    apply ht.congr'
    filter_upwards [hpos,hhigh] with T hp hi
    have hi' : (0:ℝ)<((ordinates h).prefixSites (phi T)).card := by exact_mod_cast hi
    change (_ / _ * (_ / phi T) + _ / phi T) / (_ / phi T) = _
    rw [div_mul_div_cancel₀ hi'.ne',← add_div,div_div_div_cancel_right₀ hp.ne']
  constructor
  · have hlo := normalized_low_remainder (Fintype.card LowLabel) (Filter.Eventually.of_forall
      (fun T => show lowSimple T≤_ from (Finset.card_filter_le _ _).trans (Finset.card_le_univ _)))
    simpa [fullSimple,add_comm] using res _ _ _ hS hlo
  · intro ell he he'
    obtain ⟨C,hC⟩ := low_terms_bounded h ell
    have hlo := normalized_low_remainder C hC
    simpa [fullPairs,add_assoc] using res _ _ _ (hP ell he he') hlo

#print axioms full_height_ESH
#print axioms positive_zero_height_classes
end Work2.Arithmetic
