module

public import Work2.W9CertificateCutoff
public import Work2.W8RationalCertificate

@[expose] public section

/-! The actual 17 rationally parametrized probes, their common cutoff, and
the simultaneous sharp endpoint comparisons. The numerical inputs are upper
bounds for each test's endpoint coefficient and signed convergence threshold. -/
noncomputable section
open Set MeasureTheory
namespace Work2.Arithmetic
open W8 Model Quantitative

def rationalPeriodCutoff (t C M s : ℚ) (D : CertificateTag→ℚ) (N : CertificateTag→ℕ) : ℕ :=
  certificateCutoffQ (certificateTags.map (fun i => (i.order,D i,N i))) (accuracyQ t) (endpointCutoffQ C M s)

theorem rational_period_seven {t : ℚ} (ht : 0<t) (hu : t≤1/16)
    (h : normalizedCounting) (D : CertificateTag→ℚ) (N : CertificateTag→ℕ) (hD : ∀ i,0≤D i)
    (hr : ∀ i,∀ V : ℝ,1≤V →
      ‖perTest (rationalProbe ht hu i).test V-signedTest h (rationalProbe ht hu i).test V‖ ≤
      (D i:ℝ)*(logFactor V)^i.order/V)
    (hσ : ∀ i,∀ V : ℝ,(N i:ℝ)≤V →
      ‖signedTest h (rationalProbe ht hu i).test V-sineTest (rationalProbe ht hu i).test‖ ≤ (accuracyQ t:ℝ)/2)
    (C M s : ℚ) (hC : 0≤C) (hM : 0≤M) (hs : 0<s)
    (hg : ∀ u : ℝ, (((ordinates h).signedClosed u (u+1)).card:ℝ)≤(C:ℝ)*(1+Real.log (2+|u|)))
    {V : ℝ} (hV : (rationalPeriodCutoff t C M s D N:ℝ) ≤ V) :
    (∀ hpos : 0<V, SevenBounds Suspension.phaseLaw (periodicZeta V hpos) (t:ℝ) (by exact_mod_cast ht)) ∧
    (∀ B : Set ℝ, MeasurableSet B → (∀ x∈B,|x|≤(M:ℝ)) →
      |periodicIntensity V B-((ordinates h).trueCount V M B:ℝ)/V|≤(s:ℝ)) := by
  have E := finite_cutoff_spec certificateTags (rationalProbe ht hu) D N (accuracyQ t)
    (by unfold accuracyQ;positivity) h (fun i _ => hD i) (fun i _ => hr i) (fun i _ => hσ i) C M s hC hM hs hg hV
  refine ⟨?_,E.2⟩
  intro hv
  obtain ⟨hm,hst,hl,_⟩ := periodicZeta_law V hv
  apply rational_certificate ht hu hm hst (hl 4)
  intro i hi
  simpa only [factorialTestDiscrepancy,perTest,dif_pos hv,sineTest] using E.1 i hi

#print axioms rational_period_seven
end Work2.Arithmetic
