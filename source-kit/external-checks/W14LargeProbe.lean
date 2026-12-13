module

public import W14PeriodDecay
public import Work2.W14BumpRate

meta import W14PeriodDecay
meta import Work2.W14BumpRate

@[expose] public section

/-! Large-epsilon branch of the periodization certificate.
An integral-one anchor built from the specified bump has a computable decay
constant. Both the stationary and sine statistics are unchanged by this
replacement. No equality of the finite signed statistics is used. -/
open Set MeasureTheory
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W10 Work2.Model Work2.Cutoffs Work2.W8

noncomputable def largePaperAnchor := paperAnchor ((1/4:ℚ):ℝ) (by norm_num)
noncomputable def largePaperTest := anchoredPair largePaperAnchor smallPairTest

theorem largePaperTest_strict : StrictTest largePaperTest :=
  strict_anchoredPair _ _ (paperAnchor_band (d:=((1/4:ℚ):ℝ)) (by norm_num))
    smallPairTest_band (by norm_num)

theorem largePaperTest_equiv {V : ℝ} (hV : 0<V) :
    perTest largeEpsTest V = perTest largePaperTest V ∧
    sineTest largeEpsTest = sineTest largePaperTest := by
  let X := periodicZeta V hV
  let μ := factorialPairReduced Suspension.phaseLaw X
  obtain ⟨hX,hs,hm,_⟩ := periodicZeta_law V hV
  have : IsFiniteMeasureOnCompacts μ := finiteOnCompacts_factorialPairReduced hX (hm 2)
  have hi := integrable_schwartz_factorial hX hs (hm 2) smallPairTest
  have hw : (∫ x,smallPairAnchor x)=1 := narrowAnchor_integral (1/4) (by norm_num)
  have ha : (∫ x,largePaperAnchor x)=1 := paperAnchor_integral (d:=((1/4:ℚ):ℝ)) (by norm_num)
  have eq (w : SchwartzMap ℝ ℂ) :
      perTest (anchoredPair w smallPairTest) V =
      (∫ t,w t) * ∫ u,smallPairTest u ∂μ := by
    rw [perTest, dite_eq_left hV, show (anchoredPair w smallPairTest : Coordinates 2 → ℂ) =
        (fun x => w (x 0)*smallPairTest (x 1-x 0)) from funext (anchoredPair_apply _ _)]
    exact factorial_pair_anchor hX hs (hm 2) w.integrable hi
  unfold largeEpsTest largePaperTest
  constructor
  · rw [eq,eq,hw,ha]
  · rw [sineTest,sineTest,reference_anchoredPair,reference_anchoredPair,hw,ha]

def largePaperK : ℚ := anchorBudgetQ 12 (1/4) * decayBudgetQ 6 (1/1000)
theorem largePaperK_nonneg : 0≤largePaperK :=
  mul_nonneg (anchorBudgetQ_nonneg _ (by norm_num)) (decayBudgetQ_nonneg _ _)

private theorem smallPair_decay (x : ℝ) :
    ‖smallPairTest x‖ ≤ (decayBudgetQ 6 (1/1000):ℝ)/(1+|x|)^6 := by
  rw [smallPairTest_apply,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (smallPairWeight_nonneg _),smallPairWeight]
  have h := pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one (x/2)) (n:=2)
  rw [sq_abs] at h
  refine (mul_le_of_le_one_left (chi_nonneg _) h).trans ?_
  have hc := chi_budget 6 (show (0:ℚ)<1/1000 by norm_num) x
  rw [show ((1/1000:ℚ):ℝ)*x=x/1000 by push_cast;ring] at hc
  exact hc

private theorem large_weight (x y : ℝ) :
    (1+|x|)^6*(1+|y|)^6 ≤ (1+|x|)^12*(1+|y-x|)^6 := by
  have h : 1+|y| ≤ (1+|x|)*(1+|y-x|) := by
    have ht := abs_add_le x (y-x)
    rw [add_sub_cancel] at ht
    nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg (y-x))]
  have hl := pow_le_pow_left₀ (by positivity) h 6
  rw [mul_pow] at hl
  refine (mul_le_mul_of_nonneg_left hl (by positivity : 0≤(1+|x|)^6)).trans_eq ?_
  ring

theorem largePaperTest_decay (z : Coordinates 2) :
    ‖largePaperTest z‖ ≤ (largePaperK:ℝ)*∏ j,(1+‖z j‖)^(-(6:ℝ)) := by
  have ha := paperAnchor_budget 12 (show (0:ℚ)<1/4 by norm_num) (z 0)
  have hA : 0 ≤ (anchorBudgetQ 12 (1/4):ℝ) := by
    exact_mod_cast anchorBudgetQ_nonneg 12 (show (0:ℚ)<1/4 by norm_num)
  rw [largePaperTest,anchoredPair_apply,norm_mul]
  apply (mul_le_mul ha (smallPair_decay (z 1-z 0)) (norm_nonneg _) (by positivity)).trans
  have hr (x : ℝ) : (1+‖x‖)^(-(6:ℝ))=((1+|x|)^6)⁻¹ := by
    rw [Real.rpow_neg (by positivity),Real.norm_eq_abs]
    exact congrArg Inv.inv (Real.rpow_natCast _ 6)
  rw [Fin.prod_univ_two,hr,hr,←mul_inv,←div_eq_mul_inv,div_mul_div_comm,
    show ((anchorBudgetQ 12 (1/4)):ℝ)*(decayBudgetQ 6 (1/1000):ℝ)=(largePaperK:ℝ)
      by rw [largePaperK,Rat.cast_mul]]
  exact div_le_div_of_nonneg_left (by exact_mod_cast largePaperK_nonneg) (by positivity)
    (large_weight (z 0) (z 1))

def largeSignedFloor (N : ℕ) := largePeriodFloor (periodD 2 largePaperK) N

theorem large_corollary_of_signed (rh : RiemannHypothesis) (d : ℝ) (hd : 0<d)
    (hd' : d<1/2) (ε : ℚ) (he : 25<ε) (N : ℕ)
    (hσ : ∀ V : ℝ,(N:ℝ)≤V →
      ‖signedTest (actual_normalizedCounting rh) largePaperTest V-sineTest largePaperTest‖ ≤ 1/2)
    {V : ℝ} (hV : (largeSignedFloor N:ℝ)≤V) :
    fullShortDensity (actual_normalizedCounting rh) d V < ε := by
  unfold largeSignedFloor largePeriodFloor at hV
  push_cast at hV
  have hA := (le_max_left _ _).trans hV
  have hB := (le_max_right _ _).trans hV
  obtain ⟨hv,ha⟩ := actual_short_cutoff_spec rh hd.le (by linarith) 1 (by norm_num) hA
  have hb := schwartz_cutoff_spec 2 (periodD 2 largePaperK) (1/2)
    (periodD_nonneg _ largePaperK_nonneg) (by norm_num) ((le_max_right _ _).trans hB)
  have h1 := (actual_period_decay rh largePaperTest largePaperK_nonneg largePaperTest_decay V hv).trans hb
  have h2 := hσ V ((le_max_left _ _).trans hB)
  have hh := norm_sub_le_norm_sub_add_norm_sub (perTest largePaperTest V)
    (signedTest (actual_normalizedCounting rh) largePaperTest V) (sineTest largePaperTest)
  push_cast at h1 ha
  have hv' : 0<V := zero_lt_one.trans_le hv
  have eq := largePaperTest_equiv hv'
  have hp := radius_mass_le_six hv' hd'.le (by rw [eq.1,eq.2];linarith)
  have hε : 25<(ε:ℝ) := by exact_mod_cast he
  linarith [(abs_le.mp ha).1]

#print axioms largePaperTest_strict
#print axioms largePaperTest_equiv
#print axioms largePaperTest_decay
#print axioms large_corollary_of_signed
#eval decide (2 ≤ largeSignedFloor 100)
end Work2.Arithmetic.CountBridge
