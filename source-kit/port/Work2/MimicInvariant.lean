module

public import Work2.SuspendedOccupation
public import Work2.RealErgodic
public import Work2.TheoremOne
public import Work2.MimicTwo

@[expose] public section

/-! The full real-translation action of the constructed example is
nonergodic. The witnessing event has probability exactly one sixteenth. -/
noncomputable section
open MeasureTheory Set Filter
namespace Work2.Suspension
open Model

local notation "μ" => (suspendedSource Sharpness.latticeLaw)
abbrev process (a : ℝ × (ℤ → ℕ)) := config a.1 a.2
private def doubleEvent : Set Config := {C | ∃ j : ℤ, C.occupation j = 2}

private theorem measurable_doubleEvent : MeasurableSet doubleEvent := by
  simp only [doubleEvent,setOf_exists]
  apply MeasurableSet.iUnion
  intro j
  exact (measurableSet_singleton (2:ℕ)).preimage ((measurable_pi_apply j).comp Config.measurable_occupation)

private theorem doubleEvent_iff (C : Config) (hc : C.LatticeSupported) :
    C ∈ doubleEvent ↔ ∃ x, C.mult x = 2 := by
  obtain ⟨θ,hθ,hs⟩ := hc
  constructor
  · rintro ⟨j,h⟩
    exact ⟨_,(C.occupation_eq_mult hθ hs j).symm.trans h⟩
  · rintro ⟨x,h⟩
    obtain ⟨j,rfl⟩ := hs x (by omega)
    exact ⟨j,(C.occupation_eq_mult hθ hs j).trans h⟩

private theorem event_preimage (t : ℝ) :
    process ⁻¹' ((fun C : Config => C.translate t) ⁻¹' doubleEvent) = process ⁻¹' doubleEvent := by
  ext a
  change (process a).translate t ∈ doubleEvent ↔ process a ∈ doubleEvent
  have hs : ((process a).translate t).LatticeSupported := by
    change ((config a.1 a.2).translate t).LatticeSupported
    rw [config_translate]
    exact lattice_supported _ _
  rw [doubleEvent_iff _ hs,doubleEvent_iff _ (lattice_supported _ _)]
  constructor
  · rintro ⟨x,h⟩; exact ⟨x-t,h⟩
  · rintro ⟨x,h⟩
    exact ⟨x+t,by simpa [Config.translate] using h⟩

theorem sharpness_not_ergodic : ¬ RealErgodic μ process := by
  intro he
  have ha (t : ℝ) : (fun C : Config => C.translate t) ⁻¹' doubleEvent =ᵐ[(μ).map process] doubleEvent := by
    have hpre := measurable_doubleEvent.preimage (Config.measurable_translate t)
    rw [ae_eq_set]
    constructor
    · rw [Measure.map_apply measurable_config (hpre.diff measurable_doubleEvent),
        preimage_diff,event_preimage,sdiff_self]
      exact measure_empty
    · rw [Measure.map_apply measurable_config (measurable_doubleEvent.diff hpre),
        preimage_diff,event_preimage,sdiff_self]
      exact measure_empty
  have hmass : ((μ).map process) doubleEvent = 1/16 := by
    rw [Measure.map_apply measurable_config measurable_doubleEvent]
    have hh : process ⁻¹' doubleEvent = {a | ∃ x, (process a).mult x=2} := by
      ext a
      exact doubleEvent_iff _ (lattice_supported _ _)
    rw [hh]
    exact suspended_has_double_probability
  have h := he _ measurable_doubleEvent ha
  rw [hmass] at h
  norm_num at h

theorem sharpness_not_almost_sure_simple : ¬ (∀ᵐ a ∂μ, (process a).Simple) := by
  intro h
  have hn : ∀ᵐ a ∂μ, ¬ ∃ x, (process a).mult x=2 := by
    filter_upwards [h] with a ha
    rintro ⟨x,hx⟩
    have := ha x; omega
  rw [ae_iff] at hn
  have hz : μ {a | ∃ x, (process a).mult x=2} = 0 := by simpa using hn
  rw [suspended_has_double_probability] at hz
  norm_num at hz

theorem fourth_matching_excluded_of_third (h₃ : Matches μ process 3) :
    ¬ Matches μ process 4 := by
  intro h₄
  exact sharpness_not_almost_sure_simple ((half_lattice_simplicity μ process measurable_config
    sharpness_real_stationary sharpness_unit_intensity (sharpness_local_moments 4)
    (ae_of_all _ fun a => lattice_supported a.1 a.2) sharpness_matches_two h₃ h₄).1)

#print axioms sharpness_not_ergodic
#print axioms sharpness_not_almost_sure_simple
#print axioms fourth_matching_excluded_of_third
end Work2.Suspension
