module

public import Work2.Model
public import Mathlib.Topology.Bornology.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.Fourier.FourierTransform

@[expose] public section

/-! Independent process statements from the v0.9.4 manuscript. Only the
configuration data model is shared with the development. The six targets
below do not import the corresponding proofs. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology FourierTransform ENNReal
namespace Work2.W16.Process
open Model (Config)

def S (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin (Real.pi * x) / (Real.pi * x)

def band {n : ℕ} (F : SchwartzMap (Fin n → ℝ) ℂ) : Prop :=
  let transform := fun ξ : Fin n → ℝ => ∫ x : Fin n → ℝ,
    F x * Complex.exp (((-2 * Real.pi * ∑ i, x i * ξ i : ℝ) : ℂ) * Complex.I)
  IsCompact (tsupport transform) ∧ ∀ ξ ∈ tsupport transform, ∑ i, |ξ i| < 2

def halfTranslate (C : Config) : Prop :=
  ∃ t : ℝ, ∀ x : ℝ, (∀ U : Set ℝ, IsOpen U → x ∈ U → 0 < C.countingMeasure U) →
    ∃ j : ℤ, x = t + (j : ℝ)/2

def noRepeats (C : Config) : Prop :=
  Function.Injective (fun l : (x : ℝ) × Fin (C.mult x) => l.1)

def pairLaw : Measure ℝ :=
  Measure.dirac 0 + Measure.sum fun j : ℤ =>
    ENNReal.ofReal ((1-S ((j : ℝ)/2)^2)/2) • Measure.dirac ((j : ℝ)/2)

def defectWindow (M δ : ℝ) : Set ℝ :=
  {u | |u| ≤ M ∧ δ ≤ Metric.infDist u (Set.range fun j : ℤ => (j : ℝ)/2)}

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Config)

/-- All real translates preserve the law and the mean measure is Lebesgue. -/
def baseline : Prop :=
  Measurable X ∧ (∀ t : ℝ, P.map X = P.map (fun ω => (X ω).translate t)) ∧
    P.bind (fun ω => (X ω).countingMeasure) = volume

def finiteMoment (k : ℕ) : Prop :=
  ∀ A : Set ℝ, MeasurableSet A → Bornology.IsBounded A →
    Integrable (fun ω => ((X ω).realCount A)^k) P

def correlation (n : ℕ) : Prop :=
  ∀ F : SchwartzMap (Fin n → ℝ) ℂ, band F →
    (∫ ω, ∑' l : Fin n ↪ (X ω).Label, F (fun i => (l i).1) ∂P) =
      ∫ x : Fin n → ℝ, F x * (Matrix.det (fun i j : Fin n => S (x i - x j)) : ℂ)

def through (k : ℕ) : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ k → correlation P X n

def raw (A : Set ℝ) : ℝ≥0∞ := by
  classical
  exact ∫⁻ ω, ∑' p : (X ω).Label × (X ω).Label,
    if p.1.1 ∈ Ico (0:ℝ) 1 ∧ p.2.1-p.1.1 ∈ A then (1 : ℝ≥0∞) else 0 ∂P

def factorial (A : Set ℝ) : ℝ := by
  classical
  exact (∫⁻ ω, ∑' l : Fin 2 ↪ (X ω).Label,
    if (l 0).1 ∈ Ico (0:ℝ) 1 ∧ (l 1).1-(l 0).1 ∈ A then (1 : ℝ≥0∞) else 0 ∂P).toReal

def ergodicity : Prop :=
  ∀ E : Set Config, MeasurableSet E →
    (∀ t : ℝ, (fun C : Config => C.translate t) ⁻¹' E =ᵐ[P.map X] E) →
    (P.map X) E = 0 ∨ (P.map X) E = 1

/-- Theorem 1, including raw diagonal mass. -/
def Theorem1 [IsProbabilityMeasure P] : Prop :=
  baseline P X → finiteMoment P X 4 → (∀ᵐ ω ∂P, halfTranslate (X ω)) → through P X 4 →
    (∀ᵐ ω ∂P, noRepeats (X ω)) ∧ ∀ A : Set ℝ, MeasurableSet A → raw P X A = pairLaw A

/-- Theorem 2, without any support condition. -/
def Theorem2 [IsProbabilityMeasure P] : Prop :=
  baseline P X → finiteMoment P X 4 → through P X 4 →
    ∀ d ∈ Ioo (0 : ℝ) (1/2), ∀ M : ℝ, 1 ≤ M →
      factorial P X (defectWindow M (min (1/M) ((1/2-d)/2))) ≤ 1/M^2 →
      factorial P X (Icc (-d) d) ≤ 200000000 * M ^ (-(1/4:ℝ))

/-- Corollary 2, only orders two and three. -/
def Corollary2 [IsProbabilityMeasure P] : Prop :=
  baseline P X → ergodicity P X → (∀ᵐ ω ∂P, halfTranslate (X ω)) →
  finiteMoment P X 3 → through P X 3 → ∀ᵐ ω ∂P, noRepeats (X ω)

/-- Proposition 1 uses a concrete sample space for its existence witness. -/
def Proposition1 : Prop :=
  ∃ (μ : Measure (ℝ × (ℤ → ℕ))) (Y : ℝ × (ℤ → ℕ) → Config),
    IsProbabilityMeasure μ ∧ baseline μ Y ∧ (∀ᵐ a ∂μ, halfTranslate (Y a)) ∧
    (∀ᵐ a ∂μ, ∀ x, (Y a).mult x ≤ 2) ∧ (∀ n, 1 ≤ n → n ≤ 3 → correlation μ Y n) ∧
    factorial μ Y {0} = 1/16 ∧ ¬ (∀ᵐ a ∂μ, noRepeats (Y a))

/-- With phase in [0,1/2), each cell contains only its own potential site. -/
def site (C : Config) (j : ℤ) : ℕ :=
  ⌊C.realCount (Ico ((j : ℝ)/2) ((j : ℝ)/2 + 1/2))⌋₊

def Lemma1 [IsProbabilityMeasure P] : Prop :=
  baseline P X → finiteMoment P X 3 → (∀ᵐ ω ∂P, halfTranslate (X ω)) → correlation P X 3 →
  ∀ᵐ ω ∂P, (∀ j, site (X ω) j ≤ 2) ∧
    ∀ j k, site (X ω) j = 2 → (k-j)%2 = 1 → site (X ω) k = 0

def pairAverage (w f : SchwartzMap ℝ ℂ) (L : ℝ) (C : Config) : ℝ :=
  ((∑' l : Fin 2 ↪ C.Label, w ((l 0).1 / L) * f ((l 1).1 - (l 0).1)) / (L : ℂ)).re

def Lemma2 [IsProbabilityMeasure P] : Prop :=
  baseline P X → finiteMoment P X 4 → through P X 4 →
  ∀ (w f : SchwartzMap ℝ ℂ) (b B : ℝ), b < 1/2 →
    (∀ x, star (f x) = f x ∧ f (-x) = f x) →
    (∀ x, star (w x) = w x ∧ 0 ≤ (w x).re) → (∫ x, w x) = 1 →
    tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Ioo (-b) b →
    tsupport (𝓕 (w : ℝ → ℂ)) ⊆ Icc (-B) B →
    ∃ U : ℝ → Lp ℝ 2 P, (∀ᶠ L in atTop, (fun ω => U L ω) =ᵐ[P]
      fun ω => pairAverage w f L (X ω)) ∧
      Tendsto U atTop (𝓝 (Lp.const 2 P (∫ u, (f u).re * (1 - S u ^ 2))))

end Work2.W16.Process
