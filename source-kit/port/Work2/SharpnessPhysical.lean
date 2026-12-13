module

public import Work2.SuspendedOccupation
public import Work2.CollisionBounds

@[expose] public section

/-! Multiplicities at every physical position and the zero atom of the
actual suspended reduced pair measure in Proposition 1. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Work2.Suspension
open Model
local notation "P" => (suspendedSource Sharpness.latticeLaw)

theorem sharpness_site_cap : ∀ᵐ a : ℝ × (ℤ → ℕ) ∂P, ∀ x : ℝ, (config a.1 a.2).mult x ≤ 2 := by
  have hN : ∀ᵐ a : ℝ × (ℤ → ℕ) ∂P, ∀ j, a.2 j ≤ 2 :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae Sharpness.lattice_sites_bounded
  filter_upwards [hN] with a h x
  by_cases hx : x ∈ range (point a.1)
  · obtain ⟨j,rfl⟩ := hx
    rw [config_at]
    exact h j
  · have hz : (config a.1 a.2).mult x = 0 := Function.extend_apply' a.2 (fun _ => 0) x hx
    omega

theorem sharpness_raw_zero_atom :
    (∫⁻ a : ℝ × (ℤ → ℕ), (config a.1 a.2).rawPairs {0} ∂P) = 17/16 := by
  rw [raw_zero_mass_eq_one_add_collision measurable_config sharpness_real_stationary
    sharpness_unit_intensity (sharpness_local_moments 2) (ae_of_all P (fun a => lattice_supported a.1 a.2)),
    sharpness_collision]
  norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 16)]

#print axioms sharpness_site_cap
#print axioms sharpness_raw_zero_atom
end Work2.Suspension
