module

public import Work2.W9LargeEpsilon
public import Work2.W9EndpointThreshold
public import Work2.QuantitativeTarget

@[expose] public section

/-! Final Appendix B.2 arithmetic deductions, conditional on the stated robust
bounds for the stationary periodic laws and strict test convergence. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace Work2.Arithmetic
open Work2.W10 Work2.Quantitative

def corollaryM (eps : ℝ) : ℝ := max 1 (((4*10^8)/eps)^4)

theorem corollary_scale {eps : ℝ} (he : 0<eps) (hsmall : eps≤25) :
    scale (corollaryM eps)=eps/400 := by
  have hc : 1 ≤ (4*10^8:ℝ)/eps := (le_div_iff₀ he).mpr (by linarith)
  have hM : 0<corollaryM eps := lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) (((4*10^8:ℝ)/eps)^4))
  have h := scale_fourth hM
  have he' : (eps/400)^4*(corollaryM eps)=(10:ℝ)^24 := by
    rw [corollaryM,max_eq_right (one_le_pow₀ hc)]
    field_simp <;> ring
  have hp := mul_right_cancel₀ hM.ne' (h.trans he'.symm)
  exact (pow_left_inj₀ (scale_pos hM).le (by positivity : 0≤eps/400) (by decide : 4≠0)).mp hp

theorem defect_mono (Y : Ordinates) {m M d δ V : ℝ} (hm : m≤M) (hd : δ≤d) (hV : 0≤V) :
    Y.defectDensity m d V ≤ Y.defectDensity M δ V := by
  apply div_le_div_of_nonneg_right _ hV
  apply Nat.cast_le.mpr
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj,hδ⟩ := Finset.mem_filter.mp hj
  obtain ⟨hn,ht⟩ := (Y.mem_neighbors _ _ _).mp hj
  exact Finset.mem_filter.mpr ⟨(Y.mem_neighbors _ _ _).mpr ⟨hn,ht.trans hm⟩,hd.trans hδ⟩

/-- Only the robust small-epsilon estimate for the actual periodic process, and
one genuine strict test for large epsilon, are required here. -/
theorem corollary_from_periodic (h : normalizedCounting) (hg : (ordinates h).SignedCellGrowth)
    (hLarge : Tendsto (perTest largeEpsTest) atTop (𝓝 (sineTest largeEpsTest)))
    (hRobust : ∀ d eps : ℝ, 0<d → d<1/2 → 0<eps → eps≤25 →
      let M := corollaryM eps
      ∀ᶠ V : ℝ in atTop,
        periodicIntensity V (W8.defectSet M (radius M d)) ≤ 2*(M⁻¹)^2 →
          periodicIntensity V (Icc (-d) d) ≤ 200*scale M) :
    ∀ d eps : ℝ, 0<d → d<1/2 → 0<eps →
      let M := corollaryM eps
      let δ := radius M d
      ∀ᶠ V : ℝ in atTop, eps≤(ordinates h).shortDensity d V →
        (M⁻¹)^2≤(ordinates h).defectDensity M δ V ∧
        (M⁻¹)^2≤(ordinates h).defectDensity (2*M) (δ/2) V := by
  intro d eps hd hd' he
  let M := corollaryM eps
  let δ := radius M d
  have hM : 0<M := lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) (((4*10^8:ℝ)/eps)^4))
  have hδ := radius_pos hd' hM
  change ∀ᶠ V in atTop,eps≤(ordinates h).shortDensity d V → (M⁻¹)^2 ≤ (ordinates h).defectDensity M δ V ∧ (M⁻¹)^2 ≤ (ordinates h).defectDensity (2*M) (δ/2) V
  by_cases hs : eps≤25
  · have hh := hRobust d eps hd hd' he hs
    have htt := corollary_scale he hs
    have hp : ∀ᶠ V : ℝ in atTop, periodicIntensity V (W8.defectSet M δ)≤2*M⁻¹^2 →
        periodicIntensity V (Icc (-d) d)≤eps/2 := by
      filter_upwards [hh] with V hV
      intro hv
      have q := hV hv
      change _ ≤ 200*scale (corollaryM eps) at q
      rw [htt] at q
      linarith
    have hcrit := stability_from_periodic_bound h hg d M δ eps (M⁻¹^2) hd.le hM.le he (by positivity) hp
    filter_upwards [hcrit,eventually_gt_atTop (0:ℝ)] with V hv hV
    intro hA
    have hh := hv hA
    exact ⟨hh,hh.trans (defect_mono _ (by linarith) (by change δ/2 ≤ radius M d;dsimp [δ];linarith) hV.le)⟩
  · have h7 := short_mass_le_seven h hg d hd.le hd'.le hLarge
    filter_upwards [h7] with V hv
    intro hn
    exfalso
    linarith

#print axioms corollary_from_periodic
end Work2.Arithmetic
