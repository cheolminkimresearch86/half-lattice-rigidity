module

public import Work2.Suspension
public import Work2.Conclusion

@[expose] public section

/-! Recover the occupation law of an independent uniform suspension.
The endpoint of the unit phase cell is removed only on a null set. -/
noncomputable section
open MeasureTheory Set Filter
namespace Work2.Suspension

theorem config_on_lattice (z : ℝ) (N : ℤ → ℕ) : (config z N).OnHalfLattice (z/2) := by
  intro x hx
  by_contra! hn
  apply hx
  apply Function.extend_apply' N (fun _ => 0) x
  rintro ⟨j,rfl⟩
  exact hn j (by dsimp [point]; ring)

theorem config_occupation {z : ℝ} (hz : z ∈ Ico (0:ℝ) 1) (N : ℤ → ℕ) :
    (config z N).occupation = N := by
  have hθ : z/2 ∈ Ico (0:ℝ) (1/2) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hl := config_on_lattice z N
  funext j
  rw [Model.Config.occupation_eq_mult _ hθ hl]
  rw [show z/2 + (j:ℝ)/2 = point z j by unfold point; ring,config_at]

theorem occupationLaw_suspended (μ : Measure (ℤ → ℕ)) [IsProbabilityMeasure μ] :
    Model.occupationLaw (suspendedSource μ) (fun a => config a.1 a.2) = μ := by
  have hz : ∀ᵐ z ∂phaseLaw, z ∈ Ico (0:ℝ) 1 := by
    rw [phaseLaw, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, Measure.restrict_congr_set Ioo_ae_eq_Ico]
    exact ae_restrict_mem measurableSet_Ico
  unfold Model.occupationLaw suspendedSource
  have h : (Model.Config.occupation ∘ (fun a : ℝ × (ℤ → ℕ) => config a.1 a.2)) =ᵐ[phaseLaw.prod μ] Prod.snd := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := phaseLaw) (ν := μ)).ae hz] with a ha
    exact config_occupation ha a.2
  rw [Measure.map_congr h,Measure.map_snd_prod,measure_univ,one_smul]

theorem sharpness_collision :
    Model.collision (Model.occupationLaw (suspendedSource Sharpness.latticeLaw)
      (fun a => config a.1 a.2)) = 1/16 := by
  rw [occupationLaw_suspended]
  exact Sharpness.ordered_collision_intensity

#print axioms config_occupation
#print axioms occupationLaw_suspended
#print axioms sharpness_collision
end Work2.Suspension
