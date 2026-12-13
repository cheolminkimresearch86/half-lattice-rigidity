module

public import W14ExplicitPeriod
public import Work2.W9RationalApplication

meta import W14ExplicitPeriod
meta import Work2.W9RationalApplication

@[expose] public section

/-! Numerical certificate assembly for Corollary 1. The analytic bounds on D
and N for the signed tests are explicit input obligations in both branches.
No extraction of these numbers from qualitative convergence is assumed. -/
open Set
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W8 Work2.W10 Work2.Quantitative

def periodRadiusQ (ε : ℚ) : ℚ := max 1 (((4*10^8)/ε)^4)

theorem periodRadius_cast (ε : ℚ) : (periodRadiusQ ε:ℝ) = corollaryM ε := by
  unfold periodRadiusQ corollaryM
  push_cast
  rfl

def smallPeriodFloor (ε : ℚ) (D : CertificateTag → ℚ) (N : CertificateTag → ℕ) : ℕ :=
  let M := periodRadiusQ ε
  max (actualShortCutoff (ε/4))
    (rationalPeriodCutoff (ε/400) signedCellBoundQ M (M⁻¹^2) D N)

def largePeriodFloor (D : ℚ) (N : ℕ) : ℕ :=
  max (actualShortCutoff 1) (max N (schwartzCutoffQ 2 D (1/2)))

theorem smallQ_pos {ε : ℚ} (he : 0<ε) : 0<ε/400 := by positivity
theorem smallQ_le {ε : ℚ} (hu : ε≤25) : ε/400≤1/16 := by linarith

/-- A computable period threshold conditional on the explicit numerical rows
for all 17 existing rational probes. The conclusion counts all positive partners. -/
theorem small_corollary_of_rows (rh : RiemannHypothesis) (d : ℝ) (hd : 0<d)
    (hd' : d<1/2) (ε : ℚ) (he : 0<ε) (hu : ε≤25)
    (D : CertificateTag→ℚ) (N : CertificateTag→ℕ) (hD : ∀ i,0≤D i)
    (hr : ∀ i,∀ V : ℝ,1≤V →
      let F := (rationalProbe (smallQ_pos he) (smallQ_le hu) i).test
      ‖perTest F V-signedTest (actual_normalizedCounting rh) F V‖ ≤
      (D i:ℝ)*(logFactor V)^i.order/V)
    (hσ : ∀ i,∀ V : ℝ,(N i:ℝ)≤V →
      let F := (rationalProbe (smallQ_pos he) (smallQ_le hu) i).test
      ‖signedTest (actual_normalizedCounting rh) F V-sineTest F‖ ≤ (accuracyQ (ε/400):ℝ)/2)
    {V : ℝ} (hV : (smallPeriodFloor ε D N:ℝ)≤V) :
    let h := actual_normalizedCounting rh
    let M := corollaryM ε
    let δ := radius M d
    (ε:ℝ)≤fullShortDensity h d V →
      M⁻¹^2≤fullDefectDensity h M δ V ∧ M⁻¹^2≤fullDefectDensity h (2*M) (δ/2) V := by
  let h := actual_normalizedCounting rh
  let M := periodRadiusQ ε
  let δ := radius M d
  have hp : 0<M := zero_lt_one.trans_le (le_max_left _ _)
  have hp' : 0<(M:ℝ) := by exact_mod_cast hp
  have hε : 0<(ε:ℝ) := by exact_mod_cast he
  have hε' : (ε:ℝ)≤25 := by exact_mod_cast hu
  have hδ : 0<δ := radius_pos hd' hp'
  have hcut : (max (actualShortCutoff (ε/4))
      (rationalPeriodCutoff (ε/400) signedCellBoundQ M (M⁻¹^2) D N):ℝ)≤V := by
    exact_mod_cast hV
  have hshort : (actualShortCutoff (ε/4):ℝ)≤V :=
    (le_max_left _ _).trans hcut
  have hcert : (rationalPeriodCutoff (ε/400) signedCellBoundQ M (M⁻¹^2) D N:ℝ)≤V :=
    (le_max_right _ _).trans hcut
  obtain ⟨hv,ha⟩ := actual_short_cutoff_spec rh hd.le (by linarith) (ε/4) (by positivity) hshort
  have hv' := zero_lt_one.trans_le hv
  have hc := rational_period_seven (smallQ_pos he) (smallQ_le hu) h D N hD hr hσ
    signedCellBoundQ M (M⁻¹^2) (by norm_num [signedCellBoundQ]) hp.le (by positivity)
    (explicit_signed_cells rh) hcert
  have hb : (actualEndpointCutoff M (M⁻¹^2):ℝ) ≤ V := by
    apply le_trans _ hcert
    apply Nat.cast_le.mpr
    exact (le_max_right _ _).trans (certificateFloor_le _ _ _)
  have hdef := actual_defect_upper (δ:=δ) rh M (M⁻¹^2) hp.le (by positivity) hv' hb
  have hcst : ((ε/400:ℚ):ℝ) = scale M := by
    rw [show (M:ℝ) = corollaryM ε from periodRadius_cast ε,corollary_scale hε hε']
    push_cast
    rfl
  have hS := hc.1 hv'
  obtain ⟨hX,hs,_⟩ := periodicZeta_law V hv'
  dsimp only
  rw [←periodRadius_cast ε]
  intro hbig
  have H : (M:ℝ)⁻¹^2 ≤ fullDefectDensity h M δ V := by
    by_contra! hn
    have hD' : periodicIntensity V (defectSet M δ) ≤ 2*(M:ℝ)⁻¹^2 := by
      push_cast at hdef
      exact hdef.trans (by change fullDefectDensity h M δ V + (M:ℝ)⁻¹^2 ≤ _;linarith)
    rw [periodicIntensity,dite_eq_left hv'] at hD'
    have hz := scale_fourth hp'
    rw [←hcst] at hz
    have hR := robust_short_mass hX hs hd hd' (by exact_mod_cast smallQ_pos he)
      (by push_cast; linarith [hε']) hz hD' hS
    have hlo := (abs_le.mp ha).1
    rw [periodicIntensity,dite_eq_left hv'] at hlo
    unfold shortMass at hR
    push_cast at hlo hR
    linarith
  exact ⟨H,H.trans (full_defect_mono h (by linarith) (by change δ/2≤δ;linarith) hv'.le)⟩

/-- Above 25 the single large-epsilon probe bounds the entire short count. -/
theorem large_corollary_of_row (rh : RiemannHypothesis) (d : ℝ) (hd : 0<d)
    (hd' : d<1/2) (ε : ℚ) (he : 25<ε) (D : ℚ) (N : ℕ) (hD : 0≤D)
    (hr : ∀ V : ℝ,1≤V →
      ‖perTest largeEpsTest V-signedTest (actual_normalizedCounting rh) largeEpsTest V‖ ≤
        (D:ℝ)*(logFactor V)^2/V)
    (hσ : ∀ V : ℝ,(N:ℝ)≤V →
      ‖signedTest (actual_normalizedCounting rh) largeEpsTest V-sineTest largeEpsTest‖ ≤ 1/2)
    {V : ℝ} (hV : (largePeriodFloor D N:ℝ)≤V) :
    fullShortDensity (actual_normalizedCounting rh) d V < ε := by
  unfold largePeriodFloor at hV
  push_cast at hV
  have hA := (le_max_left _ _).trans hV
  have hB := (le_max_right _ _).trans hV
  obtain ⟨hv,ha⟩ := actual_short_cutoff_spec rh hd.le (by linarith) 1 (by norm_num) hA
  have hb := schwartz_cutoff_spec 2 D (1/2) hD (by norm_num) ((le_max_right _ _).trans hB)
  have h1 := (hr V hv).trans hb
  have h2 := hσ V ((le_max_left _ _).trans hB)
  have hh := norm_sub_le_norm_sub_add_norm_sub (perTest largeEpsTest V)
    (signedTest (actual_normalizedCounting rh) largeEpsTest V) (sineTest largeEpsTest)
  push_cast at h1 ha
  have hp := radius_mass_le_six (zero_lt_one.trans_le hv) hd'.le (by linarith)
  have hε : 25<(ε:ℝ) := by exact_mod_cast he
  linarith [(abs_le.mp ha).1]

#eval largePeriodFloor 2 100
#eval decide (2 ≤ smallPeriodFloor 1 (fun _ => 2) (fun _ => 100))
#print axioms periodRadius_cast
#print axioms small_corollary_of_rows
#print axioms large_corollary_of_row
end Work2.Arithmetic.CountBridge
