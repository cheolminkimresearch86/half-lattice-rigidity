module

public import Work2.W8AllCertificates
public import Work2.W8TheoremTwo
public import Work2.W9CorollaryTransfer
public import Work2.W9SchwartzTransfer

@[expose] public section

/-! Simultaneous application of the 17 strict tests at large real period, with both
the stationary input measures and their physical pair masses explicit. -/
noncomputable section
open Filter MeasureTheory Set SchwartzMap
open scoped Topology
namespace Work2.Arithmetic
open Model W8 Quantitative

def PeriodicStrictThroughFour : Prop :=
  ∀ {n : ℕ}, 0<n → n≤4 → ∀ F : SchwartzMap (Coordinates n) ℂ, StrictTest F →
    Tendsto (perTest F) atTop (𝓝 (sineTest F))

def SignedStrictThroughFour (h : normalizedCounting) : Prop :=
  ∀ {n : ℕ}, 0<n → n≤4 → ∀ F : SchwartzMap (Coordinates n) ℂ, StrictTest F →
    Tendsto (signedTest h F) atTop (𝓝 (sineTest F))

theorem eventually_periodic_seven (h : PeriodicStrictThroughFour) {t : ℝ} (ht : 0<t) (hu : t≤1/16) :
    ∀ᶠ V : ℝ in atTop, ∀ hV : 0<V, SevenBounds Suspension.phaseLaw (periodicZeta V hV) t ht := by
  classical
  obtain ⟨T,_,ε,hε,hT⟩ := finite_seven_bounds (Ω:=ℝ) ht hu
  have hagree : ∀ᶠ V : ℝ in atTop, ∀ q∈T, ‖perTest q.test V-sineTest q.test‖≤ε := by
    have A : ∀ᶠ V : ℝ in atTop, ∀ q∈T.toFinset, ‖perTest q.test V-sineTest q.test‖≤ε := by
      apply (eventually_all_finset _).mpr
      intro q _
      exact (Metric.tendsto_nhds.mp (h q.positiveOrder q.order_le_four q.test q.strict) _ hε).mono
        fun V hv => by simpa only [dist_eq_norm] using hv.le
    simpa only [List.mem_toFinset] using A
  filter_upwards [hagree] with V hVtests
  intro hV
  obtain ⟨hX,hs,hm,_⟩ := periodicZeta_law V hV
  apply hT _ _ hX hs (hm 4)
  intro q hq
  simpa only [factorialTestDiscrepancy,perTest,dif_pos hV,sineTest] using hVtests q hq

theorem periodic_robust_of_strict (h : PeriodicStrictThroughFour) (d eps : ℝ) (hd : 0<d)
    (hd' : d<1/2) (he : 0<eps) (he' : eps≤25) :
    let M := corollaryM eps
    ∀ᶠ V : ℝ in atTop, periodicIntensity V (defectSet M (radius M d)) ≤ 2*(M⁻¹)^2 →
      periodicIntensity V (Icc (-d) d) ≤ 200*scale M := by
  let M := corollaryM eps
  have hM : 0<M := zero_lt_one.trans_le (le_max_left _ _)
  let t := scale M
  have ht : 0<t := scale_pos hM
  have hu : t≤1/16 := by change scale (corollaryM eps) ≤ _; rw [corollary_scale he he']; linarith
  filter_upwards [eventually_periodic_seven h ht hu,eventually_gt_atTop (0:ℝ)] with V hSev hV
  have law := periodicZeta_law V hV
  simp only [periodicIntensity,dif_pos hV]
  exact fun hD => robust_short_mass law.1 law.2.1 hd hd' ht hu (scale_fourth hM) hD (hSev hV)

theorem periodic_strict_of_signed (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (hσ : SignedStrictThroughFour h) : PeriodicStrictThroughFour := by
  intro n hp hn F hF
  exact periodic_limit_of_signed h hg F (hσ hp hn F hF)

theorem periodic_robust_of_signed (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (hσ : SignedStrictThroughFour h) (d eps : ℝ) (hd : 0<d) (hd' : d<1/2) (he : 0<eps) (he' : eps≤25) :
    let M := corollaryM eps
    ∀ᶠ V : ℝ in atTop, periodicIntensity V (defectSet M (radius M d)) ≤ 2*(M⁻¹)^2 →
      periodicIntensity V (Icc (-d) d) ≤ 200*scale M :=
  periodic_robust_of_strict (periodic_strict_of_signed h hg hσ) d eps hd hd' he he'

#print axioms periodic_robust_of_signed
#print axioms eventually_periodic_seven
#print axioms periodic_robust_of_strict
end Work2.Arithmetic
