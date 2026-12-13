module

public import Work2.ArithmeticCountBase
public import Work2.ZetaOccurrences
public import Work2.PeriodicMoments

@[expose] public section

/-! The actual finite base period of unfolded positive critical-line occurrences.
Real existence and measurable stationarity use no numerical zero-finding. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Work2.Arithmetic
open Model

def baseLocations (V : ℝ) (i : Fin (Fintype.card (BaseLabel V))) : ℝ :=
  unfolded (((Fintype.equivFin (BaseLabel V)).symm i).1.val)

theorem baseLocation_mem (V : ℝ) (i : Fin (Fintype.card (BaseLabel V))) :
    baseLocations V i ∈ Ioc 0 V := ((Fintype.equivFin (BaseLabel V)).symm i).1.property.2.1

theorem positive_zero_in_base (rh : RiemannHypothesis) {s : ℂ} {V : ℝ}
    (hz : riemannZeta s = 0) (ht : 0 < s.im) (hy : unfolded s.im ∈ Ioc 0 V) :
    s.im ∈ baseSites V ∧ 0 < multiplicity s.im := by
  have he := positive_zero_on_line rh hz ht
  have hz' : riemannZeta (line s.im) = 0 := (congrArg riemannZeta he).symm.trans hz
  exact ⟨⟨ht, hy, hz'⟩, (multiplicity_pos_iff _).mpr hz'⟩

def periodicZeta (V : ℝ) (hV : 0 < V) : ℝ → Config :=
  Periodization.config V hV (baseLocations V)

theorem periodicZeta_law (V : ℝ) (hV : 0 < V) :
    Measurable (periodicZeta V hV) ∧ Stationary Suspension.phaseLaw (periodicZeta V hV) ∧
    (∀ k, LocalMoment Suspension.phaseLaw (periodicZeta V hV) k) ∧
    ∀ a b : ℝ, (∫⁻ z, (periodicZeta V hV z).count (Ico a b) ∂Suspension.phaseLaw) =
      (Fintype.card (BaseLabel V) : ℝ≥0∞) * ENNReal.ofReal ((b-a)/V) :=
  ⟨Periodization.measurable_config V hV _, Periodization.stationary V hV _,
    Periodization.local_moments V hV _, Periodization.expected_Ico V hV _⟩

end Work2.Arithmetic
