module

public import W14ExplicitEndpoint
public import Work2.W12CountTotal
public import Work2.W9FullCorollary
public import Work2.W9LowPartnerThreshold

meta import W14ExplicitEndpoint
meta import Work2.W12CountTotal
meta import Work2.W9FullCorollary
meta import Work2.W9LowPartnerThreshold

@[expose] public section

/-! Effective error estimates for the real zeta law before the test hypotheses.
The constants do not need the separate PrintedZeroCount predicate. -/
open Set
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W10 Work2.Quantitative

theorem actual_low_card (rh : RiemannHypothesis) : Fintype.card LowLabel ≤ 2000000000 := by
  rw [low_card_as_strip rh]
  have H := actual_strip_unit 0
  norm_num at H
  have hh : (stripCount 0 1 : ℝ) ≤ 2000000000 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  exact_mod_cast hh

/-- The partner need not lie above the physical height one. -/
theorem actual_low_partner_count (rh : RiemannHypothesis) {d V : ℝ} (hd : d≤1) :
    lowPartnerCount (actual_normalizedCounting rh) V (Icc (-d) d) ≤ 4800000000000000000000 := by
  let h := actual_normalizedCounting rh
  refine (low_partner_bound h V d (Icc (-d) d) (fun _ hu => abs_le.mpr hu)).trans ?_
  rw [Finset.card_product,Finset.card_univ]
  exact (Nat.mul_le_mul (prefix_below_five rh h (hd.trans (by norm_num)))
    (actual_low_card rh)).trans (by decide)

def actualLowCutoff (ε : ℚ) : ℕ := ⌈max 1 (4800000000000000000000/ε)⌉₊

theorem actual_low_cutoff_spec (rh : RiemannHypothesis) {d V : ℝ}
    (hd : d≤1) (ε : ℚ) (he : 0<ε) (hV : (actualLowCutoff ε:ℝ)≤V) :
    1 ≤ V ∧ (lowPartnerCount (actual_normalizedCounting rh) V (Icc (-d) d):ℝ)/V ≤ ε := by
  have H : (max 1 (4800000000000000000000/ε):ℚ) ≤ (actualLowCutoff ε:ℚ) := Nat.le_ceil _
  have H' : max 1 (4800000000000000000000/(ε:ℝ)) ≤ V := by
    exact (show max 1 (4800000000000000000000/(ε:ℝ)) ≤ (actualLowCutoff ε:ℝ)
      by exact_mod_cast H).trans hV
  have hε : 0 < (ε:ℝ) := by exact_mod_cast he
  have hp := (le_max_left _ _).trans H'
  refine ⟨hp,(div_le_iff₀ (zero_lt_one.trans_le hp)).mpr ?_⟩
  have hb : (lowPartnerCount (actual_normalizedCounting rh) V (Icc (-d) d):ℝ) ≤ 4800000000000000000000 :=
    by exact_mod_cast actual_low_partner_count (V:=V) rh hd
  exact hb.trans (by linarith [(div_le_iff₀ hε).mp ((le_max_right _ _).trans H')])

/-- The analytic budgets for low partners and periodic wrap-around are separate. -/
def actualShortCutoff (ε : ℚ) : ℕ := max (actualLowCutoff (ε/2)) (actualEndpointCutoff 1 (ε/2))

theorem actual_short_cutoff_spec (rh : RiemannHypothesis) {d V : ℝ} (hd : 0≤d) (hu : d≤1)
    (ε : ℚ) (he : 0<ε) (hV : (actualShortCutoff ε:ℝ) ≤ V) :
    1 ≤ V ∧ |periodicIntensity V (Icc (-d) d) - fullShortDensity (actual_normalizedCounting rh) d V| ≤ ε := by
  unfold actualShortCutoff at hV
  have hl := (Nat.cast_le (α:=ℝ) |>.mpr (le_max_left _ _)).trans hV
  have hr := (Nat.cast_le (α:=ℝ) |>.mpr (le_max_right _ _)).trans hV
  obtain ⟨hp,hb⟩ := actual_low_cutoff_spec rh hu (ε/2) (by positivity) hl
  have hh := actual_endpoint_cutoff_spec rh 1 (ε/2) (by norm_num) (by positivity)
    hr (Icc (-d) d) measurableSet_Icc (fun _ hx => (abs_le.mpr hx).trans (by simpa using hu))
  have heq : (ordinates (actual_normalizedCounting rh)).trueCount V 1 (Icc (-d) d) =
      (ordinates (actual_normalizedCounting rh)).shortCount d V := by
    let Y := ordinates (actual_normalizedCounting rh)
    unfold Ordinates.trueCount Ordinates.shortCount
    rw [Periodization.sharp_card_sum]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    ext j
    simp only [Ordinates.mem_neighbors,Finset.mem_filter,Ordinates.mem_prefix,add_zero,Set.mem_Icc,
      Bool.true_eq_false,false_or,abs_le]
    constructor
    · tauto
    · rintro ⟨hn,hl,hh⟩
      exact ⟨by linarith [(Y.mem_prefix _ _).mp hi],hn,hl,hh⟩
  push_cast at hh hb
  rw [heq] at hh
  have hn : 0 ≤ (lowPartnerCount (actual_normalizedCounting rh) V (Icc (-d) d):ℝ)/V :=
    div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hp)
  refine ⟨hp,?_⟩
  rw [fullShortDensity,add_div,abs_le]
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

/-- A one-sided estimate suffices for the defect mass. The omitted partners
at low physical heights can only increase the full defect count. -/
theorem actual_defect_upper (rh : RiemannHypothesis) (M ε : ℚ) (hM : 0≤M) (he : 0<ε)
    {δ V : ℝ} (hp : 0<V) (hV : (actualEndpointCutoff M ε:ℝ) ≤ V) :
    periodicIntensity V (W8.defectSet M δ) ≤ fullDefectDensity (actual_normalizedCounting rh) M δ V + ε := by
  have hh := actual_endpoint_cutoff_spec rh M ε hM he hV (W8.defectSet M δ)
    (W8.measurable_defectSet M δ) (fun _ hx => abs_le.mpr hx.2)
  have heq := (ordinates (actual_normalizedCounting rh)).defectCount_eq_true V M δ
  rw [defectSet_eq] at heq
  rw [←heq] at hh
  have hn : 0 ≤ (lowPartnerCount (actual_normalizedCounting rh) V (W8.defectSet M δ):ℝ)/V :=
    div_nonneg (Nat.cast_nonneg _) hp.le
  rw [fullDefectDensity,add_div]
  linarith [(abs_le.mp hh).2]

#eval actualLowCutoff (1/10)
#print axioms actual_low_card
#print axioms actual_low_partner_count
#print axioms actual_low_cutoff_spec
#print axioms actual_short_cutoff_spec
#print axioms actual_defect_upper
end Work2.Arithmetic.CountBridge
