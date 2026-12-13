module

public import Work2.W8NyquistCentral
public import Work2.W8NyquistMass
public import Work2.W8QuantVariance
public import Work2.W8RobustTripleEnvelope
public import Work2.W8SmallMass
public import Work2.W8QuantWindows
public import Work2.RobustClosure

@[expose] public section

/-! Statements of Theorem 2 and the seven *intermediate* Appendix A tests.
The target proposition carries precisely the point-process hypotheses of the paper. -/
noncomputable section
open MeasureTheory Set
namespace Work2.Quantitative
open Model W8

variable {Ω : Type*} [MeasurableSpace Ω]
def radius (M d : ℝ) := min M⁻¹ ((1/2-d)/2)
def shortMass (P : Measure Ω) (X : Ω → Config) (d : ℝ) := (factorialPairReduced P X).real (Icc (-d) d)
def defectMass (P : Measure Ω) (X : Ω → Config) (M δ : ℝ) :=
  (factorialPairReduced P X).real (defectSet M δ)
def TheoremTwoTarget (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Config) : Prop :=
  Measurable X → Stationary P X → UnitIntensity P X → LocalMoment P X 4 →
  Matches P X 2 → Matches P X 3 → Matches P X 4 →
  ∀ d M : ℝ, 0<d → d<1/2 → 1≤M → defectMass P X M (radius M d) ≤ M⁻¹^2 →
    shortMass P X d ≤ 2*10^8*M^(-(1/4:ℝ))
def Lscale (t : ℝ) := 10^4*t^(-(9/8:ℝ))
def Rscale (t : ℝ) := 16*Lscale t*t^(-(3/16:ℝ))

def windowCount (C : Config) (L : ℝ) : ℝ :=
  (∑' l : C.Label, QuantWindows.w (l.1/L))/L
def weightedPair (C : Config) (L : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑' l : Fin 2 ↪ C.Label, weightedEdge QuantWindows.v f L (l 0).1 (l 1).1)/L
def ordinaryPair (C : Config) (L : ℝ) (f : ℝ → ℝ) :=
  weightedPair C L f + f 0 * windowCount C L

def SevenBounds (P : Measure Ω) (X : Ω → Config) (t : ℝ) (ht : 0<t) : Prop :=
  let L := Lscale t
  let R := Rscale t
  let K := Cutoffs.polynomialKernel t ht
  let fe := fun u => (Cutoffs.inverse (Cutoffs.edge K) u).re
  let fi := fun u => (Cutoffs.inverse (Cutoffs.inner K) u).re
  let b := centralWeight t ht
  let mi := refMean QuantWindows.v fi L
  |(processIntensity P X).toReal - 1| ≤ t/100 ∧ UnitCellL4 P X ∧
  |∫ z : Coordinates 2, tripleS (z 0) (z 1) ∂(factorialReduced P X 2)| ≤ t/(5120*R^2) ∧
  |pairing (reducedPairMeasure P X) b - sinePairing b| ≤ t/100 ∧
  (∫ ω, (windowCount (X ω) L - 1)^2 ∂P) ≤ (4*L^2)⁻¹ + t^2/100 ∧
  (∫ ω, (weightedPair (X ω) L fi - mi)^2 ∂P) ≤ 8*t + t/4 ∧
  (∫ ω, ordinaryPair (X ω) L (fun u => fe u - fi u) ∂P) ≤ 4*t+t/4

theorem radius_pos {d M : ℝ} (hd : d<1/2) (hM : 0<M) : 0<radius M d :=
  lt_min (inv_pos.mpr hM) (by linarith)

theorem theorem_two_small {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Config}
    (hX : Measurable X) (hs : Stationary P X) (hm : LocalMoment P X 2) (h₂ : Matches P X 2)
    {d M : ℝ} (hd : d≤1/2) (hM : 1≤M) (hsmall : M < 16^4*(10:ℝ)^24) :
    shortMass P X d ≤ 2*10^8*M^(-(1/4:ℝ)) := by
  have ha := Cutoffs.small_pair_mass_le_four hX hs hm h₂ hd
  have hh : 1/16 < scale M := lt_of_not_ge (fun h => (not_le_of_gt hsmall) ((scale_le_threshold (by linarith)).mp h))
  change (factorialPairReduced P X).real (Icc (-d) d) ≤ _
  unfold scale at hh
  linarith

end Work2.Quantitative
