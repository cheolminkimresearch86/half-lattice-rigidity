module

public import Work2.ConditionalCollision
public import Work2.BoundaryAtom
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! The last identification of the conditional variance in Section 5. We work
with a representative of the conditional spectral measure in [-1/2,1/2].
Both endpoint atoms are discharged by the pair formula. Matching the diffuse
part on the open interval remains an explicit fourth-order analytic input. -/

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology BigOperators ENNReal Interval
namespace Work2.Windows

noncomputable def triangleDensity : Measure ℝ :=
  volume.withDensity (fun t : ℝ => ENNReal.ofReal |t|)

theorem triangle_mass_interior :
    triangleDensity.real (Ioo (-(1/2):ℝ) (1/2)) = 1/4 := by
  let a := -(1/2 : ℝ)
  let b := (1/2 : ℝ)
  have hab : a ≤ b := by norm_num [a,b]
  have habs : (∫ x in a..b, |x|) = 1/4 := by
    have hl : (∫ x in a..0, |x|) = ∫ x in a..0, -x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num [a] : a ≤ 0)] at hx
      exact abs_of_nonpos hx.2
    have hr : (∫ x in (0:ℝ)..b, |x|) = ∫ x in (0:ℝ)..b, x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num [b] : 0 ≤ b)] at hx
      exact abs_of_nonneg hx.1
    rw [← intervalIntegral.integral_add_adjacent_intervals (continuous_abs.intervalIntegrable _ _)
      (continuous_abs.intervalIntegrable _ _),hl,hr,intervalIntegral.integral_neg,integral_id,integral_id]
    norm_num [a,b]
  change (triangleDensity (Ioo a b)).toReal = _
  rw [triangleDensity,withDensity_apply _ measurableSet_Ioo,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x => abs_nonneg x))
      continuous_abs.aestronglyMeasurable, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact habs

private theorem mass_eq_interior (τ : Measure ℝ)
    (hsupp : ∀ᵐ t ∂τ, t ∈ Icc (-(1/2):ℝ) (1/2))
    (hneg : τ {-(1/2 : ℝ)}=0) (hpos : τ {(1/2 : ℝ)}=0) :
    τ.real univ = τ.real (Ioo (-(1/2):ℝ) (1/2)) := by
  have hn : ∀ᵐ t ∂τ, t ≠ -(1/2:ℝ) := by simpa [ae_iff,Set.setOf_eq_eq_singleton] using hneg
  have hp : ∀ᵐ t ∂τ, t ≠ (1/2:ℝ) := by simpa [ae_iff,Set.setOf_eq_eq_singleton] using hpos
  have hset : univ =ᵐ[τ] (Ioo (-(1/2):ℝ) (1/2)) := by
    filter_upwards [hsupp,hn,hp] with t ht hn hp
    exact ⟨fun _ => ⟨lt_of_le_of_ne ht.1 hn.symm,lt_of_le_of_ne ht.2 hp⟩,fun _ => trivial⟩
  exact congrArg ENNReal.toReal (measure_congr hset)

theorem mass_from_interior_density (τ : Measure ℝ)
    (hsupp : ∀ᵐ t ∂τ, t ∈ Icc (-(1/2):ℝ) (1/2))
    (hlocal : τ.restrict (Ioo (-(1/2):ℝ) (1/2)) =
      triangleDensity.restrict (Ioo (-(1/2):ℝ) (1/2)))
    (hneg : τ {-(1/2 : ℝ)}=0) (hpos : τ {(1/2 : ℝ)}=0) :
    τ.real univ = 1/4 := by
  have hloc := congrArg (fun μ : Measure ℝ => μ univ) hlocal
  simp only [Measure.restrict_apply_univ] at hloc
  rw [mass_eq_interior τ hsupp hneg hpos,measureReal_def,hloc]
  exact triangle_mass_interior

/-- A real representative of the conditional Herglotz law is determined in
mass by its strict-band interior and the proved disappearance of its boundary. -/
theorem conditional_variance_eq_interior_mass (Q : Measure (ℤ → ℕ)) [IsProbabilityMeasure Q]
    (c : ℝ) (hs : ∀ i : ℤ, MeasurePreserving (siteShift i) Q Q)
    (h₂ : ∀ i, MemLp (occupationNat i) 2 Q) (hcov : PairCovarianceFormula Q c)
    (hp : Q (vacant 1) ≠ 0) (τ : Measure ℝ) [IsFiniteMeasure τ]
    (hsupp : ∀ᵐ t ∂τ, t ∈ Icc (-(1/2):ℝ) (1/2))
    (hrep : ∀ i j : ℕ, (∫ N, ((N ((2*i:ℕ):ℤ):ℝ)-1)*((N ((2*j:ℕ):ℤ):ℝ)-1)
      ∂(cond Q (vacant 1))) = ∫ t, Real.cos (((i:ℝ)-(j:ℝ))*(2*Real.pi*t)) ∂τ)
    : variance (occupationNat 0) (cond Q (vacant 1)) = τ.real (Ioo (-(1/2):ℝ) (1/2)) := by
  let ν := cond Q (vacant 1)
  letI : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite hp (measure_ne_top _ _)
  have hc₂ (i : ℕ) : MemLp (centeredOccupation i) 2 Q := (h₂ i).sub (memLp_const _)
  have hunit (i : ℕ) : MemLp (fun N => occupationNat (2*i) N - 1) 2 ν :=
    (cond_memLp_of_memLp hp (h₂ (2*i))).sub (memLp_const _)
  have hEdge := conditional_boundary_atom_zero Q c (fun i j => (hc₂ i).integrable_mul (hc₂ j))
    hcov (vacant 1) τ (fun i j => (hunit i).integrable_mul (hunit j)) hrep
  have hmass := mass_eq_interior τ hsupp (hEdge _ (Or.inr rfl)) (hEdge _ (Or.inl rfl))
  have hmean := active_parity_mean Q c hs h₂ hcov hp
  rw [variance_eq_integral (cond_memLp_of_memLp hp (h₂ 0)).aestronglyMeasurable.aemeasurable, hmean]
  have h := hrep 0 0
  simpa [occupationNat, sq, hmass] using h

theorem conditional_variance_of_interior (Q : Measure (ℤ → ℕ)) [IsProbabilityMeasure Q]
    (c : ℝ) (hs : ∀ i : ℤ, MeasurePreserving (siteShift i) Q Q)
    (h₂ : ∀ i, MemLp (occupationNat i) 2 Q) (hcov : PairCovarianceFormula Q c)
    (hp : Q (vacant 1) ≠ 0) (τ : Measure ℝ) [IsFiniteMeasure τ]
    (hsupp : ∀ᵐ t ∂τ, t ∈ Icc (-(1/2):ℝ) (1/2))
    (hrep : ∀ i j : ℕ, (∫ N, ((N ((2*i:ℕ):ℤ):ℝ)-1)*((N ((2*j:ℕ):ℤ):ℝ)-1)
      ∂(cond Q (vacant 1))) = ∫ t, Real.cos (((i:ℝ)-(j:ℝ))*(2*Real.pi*t)) ∂τ)
    (hlocal : τ.restrict (Ioo (-(1/2):ℝ) (1/2)) =
      triangleDensity.restrict (Ioo (-(1/2):ℝ) (1/2))) :
    variance (occupationNat 0) (cond Q (vacant 1)) = 1/4 := by
  rw [conditional_variance_eq_interior_mass Q c hs h₂ hcov hp τ hsupp hrep]
  have hloc := congrArg (fun μ : Measure ℝ => μ univ) hlocal
  simp only [Measure.restrict_apply_univ] at hloc
  rw [measureReal_def, hloc]
  exact triangle_mass_interior

#print axioms conditional_variance_eq_interior_mass
#print axioms triangle_mass_interior
#print axioms mass_from_interior_density
#print axioms conditional_variance_of_interior
end Work2.Windows
