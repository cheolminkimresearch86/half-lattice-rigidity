module

public import W14SmallProbe
public import W14LargeProbe
public import Work2.W14ProbeDecay

@[expose] public section

/-! The rational period floor as a total function of the as-yet-uncomputed
higher-order signed convergence rates. The statement makes the residual
requirements explicit for the active epsilon branch only. -/
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W8 Work2.Model Work2.Quantitative

def smallSignedFloor (ε : ℚ) (N : CertificateTag → ℕ) : ℕ :=
  smallDecayFloor ε (rationalProbeK (ε/400)) N

theorem small_corollary_of_signed (rh : RiemannHypothesis) (d : ℝ) (hd : 0<d)
    (hd' : d<1/2) (ε : ℚ) (he : 0<ε) (hu : ε≤25)
    (N : CertificateTag→ℕ)
    (hσ : ∀ i : CertificateTag, 2 ≤ i.order → ∀ V : ℝ,(N i:ℝ)≤V →
      let F := (rationalProbe (smallQ_pos he) (smallQ_le hu) i).test
      ‖signedTest (actual_normalizedCounting rh) F V-sineTest F‖ ≤ (accuracyQ (ε/400):ℝ)/2)
    {V : ℝ} (hV : (smallSignedFloor ε N:ℝ)≤V) :
    let h := actual_normalizedCounting rh
    let M := corollaryM ε
    let δ := radius M d
    (ε:ℝ)≤fullShortDensity h d V →
      M⁻¹^2≤fullDefectDensity h M δ V ∧ M⁻¹^2≤fullDefectDensity h (2*M) (δ/2) V :=
  small_corollary_of_decay rh d hd hd' ε he hu (rationalProbeK (ε/400)) N
    (rationalProbe_decay (smallQ_pos he) (smallQ_le hu)) hσ hV

def rationalPeriodFloor (ε : ℚ) (N : CertificateTag → ℕ) (L : ℕ) : ℕ :=
  if ε≤25 then smallSignedFloor ε N else largeSignedFloor L

theorem rational_corollary_from_signed_rates (rh : RiemannHypothesis) (d : ℝ)
    (hd : 0<d) (hd' : d<1/2) (ε : ℚ) (he : 0<ε)
    (N : CertificateTag→ℕ) (L : ℕ)
    (hσ : if hu : ε≤25 then
      ∀ i : CertificateTag, 2 ≤ i.order → ∀ V : ℝ,(N i:ℝ)≤V →
        let F := (rationalProbe (smallQ_pos he) (smallQ_le hu) i).test
        ‖signedTest (actual_normalizedCounting rh) F V-sineTest F‖ ≤ (accuracyQ (ε/400):ℝ)/2
      else ∀ V : ℝ,(L:ℝ)≤V →
        ‖signedTest (actual_normalizedCounting rh) largePaperTest V-sineTest largePaperTest‖ ≤ 1/2)
    {V : ℝ} (hV : (rationalPeriodFloor ε N L:ℝ)≤V) :
    let h := actual_normalizedCounting rh
    let M := corollaryM ε
    let δ := radius M d
    (ε:ℝ)≤fullShortDensity h d V →
      M⁻¹^2≤fullDefectDensity h M δ V ∧ M⁻¹^2≤fullDefectDensity h (2*M) (δ/2) V := by
  by_cases hu : ε≤25
  · rw [rationalPeriodFloor, ite_eq_left hu] at hV
    rw [dite_eq_left hu] at hσ
    exact small_corollary_of_signed rh d hd hd' ε he hu N hσ hV
  · rw [rationalPeriodFloor, ite_eq_right hu] at hV
    rw [dite_eq_right hu] at hσ
    intro _ _ _ hb
    exact False.elim ((large_corollary_of_signed rh d hd hd' ε (lt_of_not_ge hu) L hσ hV).not_ge hb)

#check rational_corollary_from_signed_rates
#print axioms small_corollary_of_signed
#print axioms rational_corollary_from_signed_rates
end Work2.Arithmetic.CountBridge
