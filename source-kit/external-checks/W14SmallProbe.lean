module

public import W14OnePoint
public import W14PeriodDecay

@[expose] public section

/-! The two order-one tags use the absolute zeta counting theorem.
The only remaining signed moduli are at orders two, three and four. -/
namespace Work2.Arithmetic.CountBridge
open Work2.Arithmetic Work2.W8 Work2.Model Work2.Quantitative

def selectedSignedCutoff (ε : ℚ) (K : CertificateTag → ℚ) (N : CertificateTag → ℕ)
    (i : CertificateTag) : ℕ :=
  if i.order=1 then signedOneCutoff (K i) (accuracyQ (ε/400)/2) else N i

def smallDecayFloor (ε : ℚ) (K : CertificateTag → ℚ) (N : CertificateTag → ℕ) : ℕ :=
  smallPeriodFloor ε (fun i => periodD i.order (K i)) (selectedSignedCutoff ε K N)

theorem higher_tags_count : (certificateTags.filter (fun i => 2 ≤ i.order)).length = 15 := by
  decide

private theorem order_one_rate (rh : RiemannHypothesis) {n : ℕ} (hn : n=1)
    (F : SchwartzMap (Coordinates n) ℂ) {K ε : ℚ} (hK : 0≤K) (he : 0<ε)
    (hF : ∀ z, ‖F z‖ ≤ (K:ℝ)*∏ j,(1+‖z j‖)^(-(6:ℝ)))
    {V : ℝ} (hV : (signedOneCutoff K (ε/2):ℝ)≤V) :
    ‖signedTest (actual_normalizedCounting rh) F V - sineTest F‖ ≤ (ε:ℝ)/2 := by
  subst n
  simpa using signed_one_cutoff_spec rh F hK (show 0<ε/2 by positivity) hF hV

theorem small_corollary_of_decay (rh : RiemannHypothesis) (d : ℝ) (hd : 0<d)
    (hd' : d<1/2) (ε : ℚ) (he : 0<ε) (hu : ε≤25)
    (K : CertificateTag→ℚ) (N : CertificateTag→ℕ)
    (hdec : ∀ i,0≤K i ∧ ∀ z,
      ‖(rationalProbe (smallQ_pos he) (smallQ_le hu) i).test z‖ ≤
        (K i:ℝ)*∏ j,(1+‖z j‖)^(-(6:ℝ)))
    (hσ : ∀ i : CertificateTag,2 ≤ i.order → ∀ V : ℝ,(N i:ℝ)≤V →
      let F := (rationalProbe (smallQ_pos he) (smallQ_le hu) i).test
      ‖signedTest (actual_normalizedCounting rh) F V-sineTest F‖ ≤ (accuracyQ (ε/400):ℝ)/2)
    {V : ℝ} (hV : (smallDecayFloor ε K N:ℝ)≤V) :
    let h := actual_normalizedCounting rh
    let M := corollaryM ε
    let δ := radius M d
    (ε:ℝ)≤fullShortDensity h d V →
      M⁻¹^2≤fullDefectDensity h M δ V ∧ M⁻¹^2≤fullDefectDensity h (2*M) (δ/2) V := by
  refine small_corollary_of_rows rh d hd hd' ε he hu (fun i => periodD i.order (K i))
    (selectedSignedCutoff ε K N) (fun i => periodD_nonneg _ (hdec i).1) ?_ ?_ hV
  · intro i V hv
    exact actual_period_decay rh _ (hdec i).1 (hdec i).2 V hv
  · intro i V hv
    let P := rationalProbe (smallQ_pos he) (smallQ_le hu) i
    have hp : 0 < i.order := P.positiveOrder
    by_cases hi : i.order=1
    · rw [selectedSignedCutoff, ite_eq_left hi] at hv
      exact order_one_rate rh hi P.test (hdec i).1
        (show 0 < accuracyQ (ε/400) by unfold accuracyQ;positivity) (hdec i).2 hv
    · rw [selectedSignedCutoff, ite_eq_right hi] at hv
      exact hσ i (by omega) V hv

#print axioms higher_tags_count
#print axioms small_corollary_of_decay
end Work2.Arithmetic.CountBridge
